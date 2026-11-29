#!/usr/bin/env bash
exec bash "/home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh" "/run/user/1000/leanworkflow-2accf0ced4c8a57e.compile.lock" "/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean" -j1 "$@"
