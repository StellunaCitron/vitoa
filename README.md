# vitoa

Partial Verus verification of `itoa` 1.0.19. The reference source is in `upstream/`.

**What is proved**

- For `value < 10_000`, `divmod100` returns `(value / 100, value % 100)` using the upstream multiply-and-shift calculation.
- For all `u128` inputs, `mulhi` returns the upper 128 bits of the full 256-bit product. The intermediate products and carry additions fit in `u128`.

**Trust and limits**

The proofs cover only these two helpers. They do not verify their callers, the public formatting API, or the safety of the upstream buffer operations. `verikit.toml` records the invariants relied on for the 16 unsafe audit sites in `src/lib.rs`. Neither proof uses a trusted wrapper.

**Reproduce**

```sh
cargo vk check-all
rustfmt --edition 2021 --check src/lib.rs src/u128_ext.rs
```
