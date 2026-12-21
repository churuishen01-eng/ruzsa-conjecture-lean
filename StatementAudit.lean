import Ruzsa.Proof
import Ruzsa.Sharpness

/-! Independent statement check for Definition 1 and Conjecture 2 of Delaygue–Rivoal. -/

open Polynomial Filter
open scoped ENNReal

namespace Ruzsa.StatementAudit

def Primary (a : ℕ → ℤ) : Prop :=
  ∀ n p : ℕ, Nat.Prime p → a (n + p) ≡ a n [ZMOD (p : ℤ)]

def StrictRootGrowth (a : ℕ → ℤ) : Prop :=
  Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop <
    ENNReal.ofReal (Real.exp 1)

def EventuallyPolynomial (a : ℕ → ℤ) : Prop :=
  ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N, (a n : ℚ) = P.eval (n : ℚ)

theorem conjecture_two (a : ℕ → ℤ) (ha : Primary a) (hg : StrictRootGrowth a) :
    EventuallyPolynomial a := by
  have hd : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n + p) - a n :=
    fun p hp n => Int.modEq_iff_dvd.mp (ha n p hp).symm
  obtain ⟨P,hP⟩ := Ruzsa.primary_pseudo_polynomial a hd hg
  exact ⟨P, 0, fun n _ => (hP n).symm⟩

/-- Under the prime-step congruences a polynomial valid on a tail already
agrees with the sequence at every index. This does not use a growth assumption. -/
theorem tail_eq_all (a : ℕ → ℤ) (ha : Primary a) (P : ℚ[X]) (N : ℕ)
    (h : ∀ n ≥ N, (a n : ℚ) = P.eval (n : ℚ)) :
    ∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ) := by
  let Q : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  obtain ⟨D,hD,hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  have hd : D ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hD
  have he (m : ℕ) : ((Q.eval (m:ℤ) : ℤ) : ℚ) = (D:ℚ) * P.eval (m:ℚ) := by
    have heq := Polynomial.eval_map_apply (p := Q) (algebraMap ℤ ℚ) (m : ℤ)
    change Q.map (algebraMap ℤ ℚ) = D • P at hQ
    rw [hQ, Polynomial.eval_smul] at heq
    simpa only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast,
      zsmul_eq_mul] using heq.symm
  intro n
  have h0 : D * a n = Q.eval (n:ℤ) := by
    by_contra hne
    let R := D * a n - Q.eval (n:ℤ)
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (R.natAbs + N + 1)
    have hi : D * a (n+p) = Q.eval ((n+p:ℕ):ℤ) := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, he, h _ (by omega)]
    have hj := (ha n p hpr).mul_left D
    rw [hi] at hj
    have hk : Q.eval (n:ℤ) ≡ Q.eval ((n+p:ℕ):ℤ) [ZMOD (p:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      simpa using Polynomial.sub_dvd_eval_sub (((n+p : ℕ):ℤ)) (n:ℤ) Q
    have hh : p ∣ R.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr
        (Int.modEq_iff_dvd.mp (hk.trans hj))
    have hr : R ≠ 0 := sub_ne_zero.mpr hne
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) hh
    omega
  apply mul_left_cancel₀ (show (D:ℚ) ≠ 0 by exact_mod_cast hd)
  rw [← Int.cast_mul, h0, he]

/-- The endpoint e fails even with eventual equality as the target. -/
theorem endpoint_fails :
    ∃ a : ℕ → ℤ, Primary a ∧
      Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
        ENNReal.ofReal (Real.exp 1) ∧ ¬EventuallyPolynomial a := by
  obtain ⟨a,hall,hroot,hne⟩ := Ruzsa.ruzsa_sharpness
  have ha : Primary a := fun n p _ => (Int.modEq_iff_dvd.mpr (hall p n)).symm
  refine ⟨a, ha, hroot, ?_⟩
  rintro ⟨P,N,hP⟩
  exact hne ⟨P, tail_eq_all a ha P N hP⟩

end Ruzsa.StatementAudit

#print axioms Ruzsa.primary_pseudo_polynomial
#print axioms Ruzsa.ruzsa_conjecture
#print axioms Ruzsa.StatementAudit.conjecture_two
#print axioms Ruzsa.StatementAudit.tail_eq_all

#print axioms Ruzsa.StatementAudit.endpoint_fails

