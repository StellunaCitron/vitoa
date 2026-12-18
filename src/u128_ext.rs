use vstd::prelude::*;

#[cfg(feature = "no-panic")]
use no_panic::no_panic;

/// Multiply unsigned 128 bit integers, return upper 128 bits of the result
#[inline]
#[cfg_attr(feature = "no-panic", no_panic)]
#[verus_verify]
#[verus_spec(returns ((x as nat * y as nat) / 0x1_0000_0000_0000_0000_0000_0000_0000_0000nat) as u128)]
pub(crate) fn mulhi(x: u128, y: u128) -> u128 {
    let x_lo = x as u64;
    let x_hi = (x >> 64) as u64;
    let y_lo = y as u64;
    let y_hi = (y >> 64) as u64;

    proof! {
        lemma_split(x);
        lemma_split(y);
        lemma_product_bound(x_lo, y_lo);
        lemma_product_bound(x_lo, y_hi);
        lemma_product_bound(x_hi, y_lo);
        lemma_product_bound(x_hi, y_hi);
        lemma_split((x_lo * y_lo) as u128);
    }
    // handle possibility of overflow
    let carry = (u128::from(x_lo) * u128::from(y_lo)) >> 64;
    let m = u128::from(x_lo) * u128::from(y_hi) + carry;
    proof! { lemma_split(m); }
    let high1 = m >> 64;

    let m_lo = m as u64;
    proof_decl! { let ghost cross = x_hi * y_lo + m_lo; }
    proof! { lemma_split(cross as u128); }
    let high2 = (u128::from(x_hi) * u128::from(y_lo) + u128::from(m_lo)) >> 64;

    proof! {
        let base = 0x1_0000_0000_0000_0000int;
        assert(x * y == (x_hi * base + x_lo) * (y_hi * base + y_lo));
        assert((x_hi * base + x_lo) * (y_hi * base + y_lo)
            == x_hi * y_hi * base * base + (x_hi * y_lo + x_lo * y_hi) * base + x_lo * y_lo)
            by (nonlinear_arith);
        assert(x * y == (x_hi * y_hi + high1 + high2) * base * base
            + (cross % base) * base + (x_lo * y_lo) % base);
    }
    u128::from(x_hi) * u128::from(y_hi) + high1 + high2
}

// Auxiliary proofs
verus! {

proof fn lemma_split(word: u128)
    ensures
        word >> 64 == word / 0x1_0000_0000_0000_0000,
        word as u64 == word % 0x1_0000_0000_0000_0000,
{
    assert(word >> 64 == word / 0x1_0000_0000_0000_0000u128) by (bit_vector);
    assert(word as u64 as u128 == word % 0x1_0000_0000_0000_0000u128) by (bit_vector);
}

proof fn lemma_product_bound(left: u64, right: u64)
    ensures 0 <= left * right <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001int,
{
    assert(0 <= left * right <= 0xffff_ffff_ffff_fffe_0000_0000_0000_0001int)
        by (nonlinear_arith);
}

} // verus!
