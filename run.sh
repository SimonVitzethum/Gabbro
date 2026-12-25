#!/bin/sh
# Builds the checker and runs it: run.sh [arguments]
cd "$(dirname "$0")" || exit 1
( cd .scratch-syntax/gab && cargo build --release -j 8 > b.out 2>&1 || { grep -E '^error' -A 9 b.out | head -c 4000; exit 1; } ) || exit 1
exec timeout "${TMO:-600}" .scratch-syntax/gab/target/release/gab "$@"
