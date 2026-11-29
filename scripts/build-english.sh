#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../english"
pdflatex -interaction=nonstopmode -halt-on-error wreath-one-step-presentation.tex
pdflatex -interaction=nonstopmode -halt-on-error wreath-one-step-presentation.tex
