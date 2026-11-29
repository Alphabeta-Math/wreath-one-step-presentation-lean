#!/usr/bin/env python3
"""Project-local model selection and five-worker concurrency bound.

The native TypeScript driver owns all workflow dispatch, reviews and gates.
This wrapper changes only the model for endpoint-reviewer requests, as the
owner explicitly requested; other command arguments and outputs pass through.
"""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
prompt = sys.stdin.buffer.read()
review = prompt.startswith(b'- Independently check only the translated endpoint')
args = list(sys.argv[1:])
model = 'gpt-6.1-sol' if review else 'gpt-6.2-sol'
if '--model' not in args:
    raise SystemExit('Native workflow model argument is required')
args[args.index('--model') + 1] = model
real = os.environ.get('YOUNG_CODEX_REAL_BIN') or shutil.which('codex')
if not real or Path(real).resolve() == Path(__file__).resolve():
    raise SystemExit('Cannot resolve the actual codex executable')
slots = root / '.lake' / 'agent-slots'
slots.mkdir(parents=True, exist_ok=True)
slot = None
while slot is None:
    for n in range(5):
        candidate = open(slots / str(n), 'a')
        try:
            fcntl.flock(candidate, fcntl.LOCK_EX | fcntl.LOCK_NB)
            slot = candidate
            break
        except BlockingIOError:
            candidate.close()
    if slot is None:
        time.sleep(0.25)
record = {'event': 'start', 'time': time.time(), 'pid': os.getpid(),
          'model': model, 'reasoning': 'high',
          'endpoint_reviewer': review,
          'prompt_sha256': hashlib.sha256(prompt).hexdigest()}
log = root / '.lake' / 'agent-models.jsonl'
with open(log, 'a') as stream:
    fcntl.flock(stream, fcntl.LOCK_EX)
    stream.write(json.dumps(record) + '\n')
    stream.flush()
try:
    result = subprocess.run([real, *args], input=prompt)
    record.update(event='end', time=time.time(), exit_code=result.returncode)
    with open(log, 'a') as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        stream.write(json.dumps(record) + '\n')
    raise SystemExit(result.returncode)
finally:
    slot.close()
