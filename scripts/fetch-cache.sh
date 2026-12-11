#!/usr/bin/env bash
# Fetch prebuilt oleans into the shared package directory .lake/packages: Mathlib's from
# cache.mathlib.org, TauCeti's from cache.taucetiproject.org (input-to-output mappings only; Lake
# then downloads each artifact on demand during `lake build`, verifying its hash). Without this,
# `lake build` compiles the needed part of TauCeti (~700 modules) from source, which takes hours.
# All packages of the repository (lib/, papers/*) use the same packages and pins.
set -euo pipefail
cd "$(dirname "$0")/../lib"
export LAKE_CONFIG="$PWD/../scripts/lake-cache.toml"
lake exe cache get
lake cache get --service tauceti-public --repo TauCetiProject/TauCeti --package TauCeti \
  --mappings-only
