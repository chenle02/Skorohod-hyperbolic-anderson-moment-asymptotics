#!/bin/sh
# Build the posted source with pdfLaTeX. Pass an output directory or use
# the temporary directory printed below. The posted PDF remains alongside this script.
set -eu
paper_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build_dir=${1:-$(mktemp -d)}
mkdir -p -- "$build_dir"
build_dir=$(CDPATH='' cd -- "$build_dir" && pwd)
cd "$paper_dir/source"
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir="$build_dir" BCW-exact-moments12.tex
printf 'Built %s/BCW-exact-moments12.pdf\n' "$build_dir"
