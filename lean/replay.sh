#!/bin/sh
# With pinned Lean and compatible mathlib dependencies already available.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH to pinned Mathlib and transitive dependency object paths}"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Blocks Pressure Envelope Duplication Uniqueness Main ThreeTransitions CommonRouting CommonEntropyEnvelope CommonStrictGap CommonPhaseFace CommonPhaseAssembly; do
 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
 leanchecker -v "$m"
done
