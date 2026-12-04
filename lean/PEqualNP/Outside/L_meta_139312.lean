import Mathlib.Data.Nat.Log
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139312 : (∀ N t : ℕ, t ≤ Nat.clog 2 (N + 1) → 2 ^ (t + 1) - 1 ≤ 4 * N + 3) := by
  intro N t ht
  have hpow : 2 ^ t ≤ 2 ^ Nat.clog 2 (N + 1) := Nat.pow_le_pow_right (by decide) ht
  cases hc : Nat.clog 2 (N + 1) with
  | zero =>
    rw [hc] at hpow
    have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    omega
  | succ k =>
    have hlt : k < Nat.clog 2 (N + 1) := by omega
    have hkl : 2 ^ k < N + 1 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [hc] at hpow
    omega
