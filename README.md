# erdos728-small-prime

Lean 4 / Mathlib formalization of the small-prime annihilation proof of
Erdős Problem #728.

## Requirements

- Lean toolchain: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `v4.36.0` (see `lakefile.toml` and `lake-manifest.json`)

## Build and verification

```bash
lake build
grep -RInE '\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b' --include='*.lean' .
lake env lean CheckAxioms.lean
```

Expected final audit line:

```text
'Erdos728.erdos728Main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Main result

The statement is `Erdos728.erdos728Statement` in `Erdos728SmallPrime/Problem.lean`;
the proved theorem is `Erdos728.erdos728Main` in
`Erdos728SmallPrime/Assembly.lean`.

The proof follows the deterministic small-prime annihilation route. It imports
only Mathlib and does not import or copy the earlier higher-power
carry-compensation Lean development.

## Files

- `Erdos728SmallPrime/` — 16 library modules
- `Erdos728SmallPrime.lean` — root import module
- `CheckAxioms.lean` — `#print axioms Erdos728.erdos728Main`
- `ARCHITECTURE.md` — module DAG, declaration map, design deviations
- `GOAL_STATE.md` — current status and verification commands
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — pinned build configuration
- `LICENSE` — MIT license for the Lean source and documentation
- `CITATION.cff` — citation metadata for this artifact

## Author

Shangru Li, Chengdu Jincheng College, Chengdu, Sichuan, China.

## License

The Lean source and documentation in this repository are released under the
MIT License. See `LICENSE`.
