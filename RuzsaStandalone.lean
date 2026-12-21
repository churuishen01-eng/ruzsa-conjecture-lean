module

public import Mathlib

/-!
# Congruence preserving sequences and primary pseudo-polynomials

Standalone version. Lean 4.37.1, mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.

* Ruzsa.primary_pseudo_polynomial : prime-step version (Delaygue–Rivoal, Conjecture 2).
* Ruzsa.ruzsa_conjecture : all moduli (Ruzsa, Conjecture 1 in the same paper).
* Ruzsa.ruzsa_sharpness : an example at equality, even for all moduli.

See https://arxiv.org/pdf/2102.01534#page=3 for both formulations.
Each section corresponds to one file in the modular project.
-/

@[expose] public section

-- ================================================================
-- Ruzsa.Basic
-- ================================================================
section

/-! Coefficientwise operations used for the Newton transform. -/
noncomputable section
namespace Ruzsa

def bop (j : ℕ) (g : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (n.choose j : ℤ) * PowerSeries.coeff n g

@[simp] theorem coeff_bop (j : ℕ) (g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (bop j g) = (n.choose j : ℤ) * PowerSeries.coeff n g := by
  simp [bop]

@[simp] theorem bop_zero (g : PowerSeries ℤ) : bop 0 g = g := by
  ext n
  simp

def theta (g : PowerSeries ℤ) : PowerSeries ℤ := bop 1 g

@[simp] theorem coeff_theta (g : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (theta g) = (n : ℤ) * PowerSeries.coeff n g := by
  simp [theta]

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Control
-- ================================================================
section

/-! Bounds needed on the columns of a formal series. -/

noncomputable section
namespace Ruzsa
open Polynomial

def ShortJet (g : PowerSeries ℤ) (R : ℕ) (u : PowerSeries ℤ) : Prop :=
  ∃ d : ℕ, d ≤ R ∧ ∃ c : Fin (d+1) → ℤ,
    (∀ j, (c j).natAbs ≤ R) ∧ u = ∑ j, (c j : PowerSeries ℤ) * bop j.val g

def Controlled (g : PowerSeries ℤ) : Prop :=
  (∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {R : ℕ}, 1 ≤ R →
    ∀ f : ι → PowerSeries ℤ, (∀ i, ShortJet g R (f i)) →
    ∀ l : ι → ℕ, (∀ i, l i ≤ R) →
    ∀ c : ι → ℤ,
      (∀ n < K * R, ∑ i, c i * PowerSeries.coeff n (PowerSeries.X ^ l i * f i) = 0) →
      ∑ i, (c i : PowerSeries ℤ) * (PowerSeries.X ^ l i * f i) = 0) ∧
  (∀ K : ℕ, ∃ B : ℕ, ∀ {R : ℕ}, 1 ≤ R →
    ∀ u, ShortJet g R u → ∀ l : ℕ, l ≤ R → ∀ n < K * R,
      |((PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ l * u) : ℤ) : ℝ)| ≤ Real.exp ((B : ℝ) * R))

def RowIndep {ι : Type} [Fintype ι] (Y : ι → PowerSeries ℤ) : Prop :=
  ∀ P : ι → ℤ[X], (∑ i, (P i : PowerSeries ℤ) * Y i) = 0 → ∀ i, P i = 0

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Binomial
-- ================================================================
section

/-!
# Integer-valued polynomials in the binomial basis

The Newton coefficients are obtained by solving a unit lower triangular
system over the integers.  Equality of the two polynomials then follows
from evaluation at the first d + 1 nonnegative integers.
-/

noncomputable section
open Polynomial Finset

namespace Ruzsa

/-- The polynomial X(X-1)⋯(X-k+1)/k! over ℚ. -/
def binomPoly (k : ℕ) : ℚ[X] := Ring.choose (X : ℚ[X]) k

theorem factorial_mul_choose_prod {S : Type*} [CommRing S] [BinomialRing S]
    (k : ℕ) (x : S) :
    (k.factorial : S) * Ring.choose x k = ∏ i ∈ range k, (x - i) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction k with
  | zero => simp [Polynomial.smeval_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, prod_range_succ]
    simp

theorem factorial_mul_binomPoly (k : ℕ) :
    (k.factorial : ℚ[X]) * binomPoly k = ∏ i ∈ range k, (X - (i : ℚ[X])) :=
  factorial_mul_choose_prod k (X : ℚ[X])

theorem binomPoly_aeval {S : Type*} [Ring S] [Algebra ℚ S] [BinomialRing S]
    (k : ℕ) (x : S) : aeval x (binomPoly k) = Ring.choose x k := by
  unfold binomPoly
  rw [Ring.map_choose, Polynomial.aeval_X]

theorem binomPoly_eval (k : ℕ) (x : ℚ) :
    (binomPoly k).eval x = Ring.choose x k := by
  change evalRingHom x (Ring.choose (X : ℚ[X]) k) = _
  rw [Ring.map_choose]
  simp

@[simp] theorem binomPoly_eval_int (k : ℕ) (l : ℤ) :
    (binomPoly k).eval (l : ℚ) = ((Ring.choose l k : ℤ) : ℚ) := by
  rw [binomPoly_eval]
  exact (Ring.map_choose (Int.castRingHom ℚ) l k).symm

@[simp] theorem binomPoly_eval_nat (k n : ℕ) :
    (binomPoly k).eval (n : ℚ) = (n.choose k : ℚ) := by
  rw [binomPoly_eval, Ring.choose_natCast]

theorem binomPoly_natDegree_le (k : ℕ) : (binomPoly k).natDegree ≤ k := by
  have h : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← Polynomial.natDegree_C_mul (p := binomPoly k) h, map_natCast,
    factorial_mul_binomPoly]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simp only [← Polynomial.C_eq_natCast, Polynomial.natDegree_X_sub_C]
  simp

private theorem newtonValues (b : ℕ → ℤ) (m : ℕ) :
    ∃ c : ℕ → ℤ, ∀ n < m, b n = ∑ k ∈ range m, c k * (n.choose k : ℤ) := by
  induction m with
  | zero => exact ⟨fun _ => 0, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    let a := b m - ∑ k ∈ range m, c k * (m.choose k : ℤ)
    let c' : ℕ → ℤ := fun k => if k = m then a else c k
    refine ⟨c', ?_⟩
    intro n hn
    have hsum : (∑ k ∈ range m, c' k * (n.choose k : ℤ)) =
        ∑ k ∈ range m, c k * (n.choose k : ℤ) := by
      refine sum_congr rfl ?_
      intro k hk
      simp [c', (mem_range.mp hk).ne]
    rw [sum_range_succ, hsum]
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with he | hl
    · subst n
      simp [c', a]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simpa only [Nat.cast_zero, mul_zero, add_zero] using hc n hl

/-- Only values at the first d + 1 nonnegative integers are needed. -/
theorem exists_newton_int_of_prefix (P : ℚ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (hv : ∀ n : ℕ, n ≤ d → ∃ z : ℤ, P.eval (n : ℚ) = (z : ℚ)) :
    ∃ c : ℕ → ℤ, P = ∑ k ∈ range (d+1), C (c k : ℚ) * binomPoly k := by
  have hv' (n : ℕ) : ∃ z : ℤ, n ≤ d → P.eval (n : ℚ) = (z : ℚ) := by
    by_cases h : n ≤ d
    · obtain ⟨z, hz⟩ := hv n h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hn => (h hn).elim⟩
  choose b hb using hv'
  obtain ⟨c, hc⟩ := newtonValues b (d+1)
  refine ⟨c, ?_⟩
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin (d+1) => (i.val : ℚ))
  · intro i j h
    exact Fin.ext (Nat.cast_injective (R := ℚ) h)
  · intro i
    rw [hb i.val (Nat.le_of_lt_succ i.isLt), hc i.val i.isLt, Polynomial.eval_finsetSum]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Polynomial.eval_mul,
      Polynomial.eval_C, binomPoly_eval_nat]
  · rw [Fintype.card_fin, Nat.lt_succ_iff, max_le_iff]
    refine ⟨hd, Polynomial.natDegree_sum_le_of_forall_le _ _ ?_⟩
    intro i hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((binomPoly_natDegree_le i).trans (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem exists_newton_int (P : ℚ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (hv : ∀ n : ℕ, ∃ z : ℤ, P.eval (n : ℚ) = (z : ℚ)) :
    ∃ c : ℕ → ℤ, P = ∑ k ∈ range (d+1), C (c k : ℚ) * binomPoly k :=
  exists_newton_int_of_prefix P d hd (fun n _ => hv n)

theorem binomPoly_mul_newton (p j : ℕ) :
    ∃ c : ℕ → ℤ,
      binomPoly p * binomPoly j = ∑ i ∈ range (p+j+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · exact Polynomial.natDegree_mul_le_of_le (binomPoly_natDegree_le p) (binomPoly_natDegree_le j)
  · intro n
    exact ⟨(n.choose p : ℤ) * n.choose j, by simp⟩

theorem binomPoly_pow_newton (p j : ℕ) :
    ∃ c : ℕ → ℤ,
      binomPoly p ^ j = ∑ i ∈ range (p*j+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · simpa only [Nat.mul_comm j p] using
      Polynomial.natDegree_pow_le_of_le j (binomPoly_natDegree_le p)
  · intro n
    exact ⟨(n.choose p : ℤ) ^ j, by simp⟩

theorem binomPoly_pow_mul_newton (p j k : ℕ) :
    ∃ c : ℕ → ℤ,
      binomPoly p ^ j * binomPoly k =
        ∑ i ∈ range (p*j+k+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · refine Polynomial.natDegree_mul_le_of_le ?_ (binomPoly_natDegree_le k)
    simpa only [Nat.mul_comm j p] using
      Polynomial.natDegree_pow_le_of_le j (binomPoly_natDegree_le p)
  · intro n
    exact ⟨(n.choose p : ℤ) ^ j * n.choose k, by simp⟩

theorem X_mul_binomPoly_pow_newton (p j : ℕ) :
    ∃ c : ℕ → ℤ,
      X * binomPoly p ^ j =
        ∑ i ∈ range (p*j+1+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · rw [Nat.add_comm (p*j) 1]
    refine Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_X_le ?_
    simpa only [Nat.mul_comm j p] using
      Polynomial.natDegree_pow_le_of_le j (binomPoly_natDegree_le p)
  · intro n
    exact ⟨(n : ℤ) * (n.choose p : ℤ) ^ j, by simp⟩

theorem binomPoly_affine_newton (u v j : ℕ) :
    ∃ c : ℕ → ℤ,
      (binomPoly j).comp (C (u : ℚ) + C (v : ℚ) * X) =
        ∑ i ∈ range (j+1), C (c i : ℚ) * binomPoly i := by
  apply exists_newton_int
  · rw [Polynomial.natDegree_comp]
    have hlin : (C (u : ℚ) + C (v : ℚ) * X).natDegree ≤ 1 := by
      exact Polynomial.natDegree_add_le_of_degree_le
        (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
    simpa only [Nat.mul_one] using Nat.mul_le_mul (binomPoly_natDegree_le j) hlin
  · intro n
    refine ⟨((u + v*n).choose j : ℤ), ?_⟩
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using
      binomPoly_eval_nat j (u + v*n)

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.RankDet
-- ================================================================
section

/-!
Determinant estimate for rows sampled with minimal total index.
The prime congruence is imposed coordinate by coordinate.  Multilinearity
avoids any need to choose a basis in positive characteristic.
-/

namespace Ruzsa
namespace RankDet

open Finset Matrix

variable {d : ℕ}

/-- The square matrix obtained by sampling the row function at the indices in n. -/
def sample (v : ℕ → Fin d → ℤ) (n : Fin d → ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of (fun i => v (n i))

/-- A minor is minimal if moving some rows earlier without moving any row
later forces a zero determinant. -/
def Minimal (v : ℕ → Fin d → ℤ) (n : Fin d → ℕ) : Prop :=
  ∀ m : Fin d → ℕ, (∀ i, m i ≤ n i) → (∑ i, m i) < (∑ i, n i) →
    (sample v m).det = 0

lemma injective_indices {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hne : (sample v n).det ≠ 0) : Function.Injective n := by
  intro i j hij
  by_contra h
  exact hne (Matrix.det_zero_of_row_eq h (by funext k; simp [sample, hij]))

/-- Subtracting the row p places earlier, everywhere that such a row
exists, preserves the determinant. -/
lemma subtract_rows {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hmin : Minimal v n) (p : ℕ) (hp : 0 < p) :
    (Matrix.of (fun i => v (n i) +
      (if p ≤ n i then -v (n i - p) else 0))).det = (sample v n).det := by
  classical
  let a (i : Fin d) := v (n i)
  let b (i : Fin d) := if p ≤ n i then -v (n i - p) else 0
  change Matrix.detRowAlternating (a + b) = Matrix.detRowAlternating a
  rw [AlternatingMap.map_add_univ]
  rw [Fintype.sum_eq_single (univ : Finset (Fin d))]
  · simp
  intro s hs
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs)
  let m (j : Fin d) := if j ∈ s then n j else n j - p
  let u (j : Fin d) : ℤ := if j ∈ s then 1 else if p ≤ n j then -1 else 0
  have he : s.piecewise a b = fun j => u j • v (m j) := by
    funext j
    by_cases hj : j ∈ s
    · simp [a, u, m, hj]
    · by_cases hjp : p ≤ n j <;> simp [b, u, m, hj, hjp]
  rw [he, AlternatingMap.map_smul_univ]
  by_cases hip : p ≤ n i
  · have hlt : (∑ j, m j) < (∑ j, n j) := by
      apply Finset.sum_lt_sum
      · intro j _
        simp only [m]
        split <;> omega
      · exact ⟨i, mem_univ _, by simp only [m, ite_eq_right hi]; omega⟩
    have hz := hmin m (by intro j; simp only [m]; split <;> omega) hlt
    change _ • (sample v m).det = _
    rw [hz, smul_zero]
  · have hz : (∏ j, u j) = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [u,hi,hip])
    rw [hz, zero_smul]

lemma prime_dvd_det {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hmin : Minimal v n) (p : ℕ) (hp : 0 < p)
    (hperiod : ∀ i j, (p : ℤ) ∣ v (i + p) j - v i j) :
    (∏ i, if p ≤ n i then (p : ℤ) else 1) ∣ (sample v n).det := by
  let e (i : Fin d) : ℤ := if p ≤ n i then p else 1
  let a : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of (fun i => v (n i) + (if p ≤ n i then -v (n i - p) else 0))
  have hv (i j : Fin d) : e i ∣ a i j := by
    by_cases h : p ≤ n i
    · simpa [e, a, h, Nat.sub_add_cancel h, sub_eq_add_neg] using hperiod (n i - p) j
    · simp [e, h]
  choose b hb using hv
  have hmat : a = Matrix.of (fun i j => e i * (Matrix.of b) i j) := by
    ext i j
    exact hb i j
  change (∏ i, e i) ∣ _
  rw [← subtract_rows hmin p hp]
  change _ ∣ a.det
  rw [hmat, Matrix.det_mul_column]
  exact dvd_mul_right _ _

/-- Every prime contributes one factor for each row whose index reaches it. -/
theorem primorial_dvd_det {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ} {R : ℕ}
    (hmin : Minimal v n)
    (hperiod : ∀ p : ℕ, p.Prime → R < p → ∀ i j, (p : ℤ) ∣ v (i + p) j - v i j) :
    (∏ i, ∏ p ∈ (range (n i + 1)).filter (fun p => p.Prime ∧ R < p), (p : ℤ)) ∣
      (sample v n).det := by
  let S := (range ((∑ i, n i) + 1)).filter (fun p => p.Prime ∧ R < p)
  have he (i : Fin d) :
      (∏ p ∈ (range (n i + 1)).filter (fun p => p.Prime ∧ R < p), (p : ℤ)) =
      ∏ p ∈ S, if p ≤ n i then (p : ℤ) else 1 := by
    rw [← Finset.prod_filter]
    have hle : n i ≤ ∑ j, n j :=
      Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)
    congr 1
    ext p
    simp only [S, mem_filter, mem_range]
    constructor
    · rintro ⟨hp,hpr⟩
      exact ⟨⟨by omega,hpr⟩,by omega⟩
    · rintro ⟨⟨-, hpr⟩, hp⟩
      exact ⟨by omega, hpr⟩
  simp_rw [he]
  rw [Finset.prod_comm]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    have hp' := (mem_filter.mp hp).2.1
    have hq' := (mem_filter.mp hq).2.1
    have hpc := (Nat.coprime_primes hp' hq').mpr hpq
    change IsCoprime (∏ i, if p ≤ n i then (p : ℤ) else 1)
      (∏ i, if q ≤ n i then (q : ℤ) else 1)
    refine IsCoprime.prod_left (fun i _ => IsCoprime.prod_right (fun j _ => ?_))
    split
    · split
      · exact hpc.isCoprime
      · exact isCoprime_one_right
    · exact isCoprime_one_left
  · intro p hp
    obtain ⟨hpr, hR⟩ := (mem_filter.mp hp).2
    exact prime_dvd_det hmin p hpr.pos (hperiod p hpr hR)


/-- Leibniz estimate with a separate upper bound for each row. -/
lemma det_abs_le (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (hu : ∀ i j, |A i j| ≤ u i) :
    |A.det| ≤ (d.factorial : ℝ) * ∏ i, u i := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  change abv A.det ≤ _
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin d), abv (Equiv.Perm.sign σ • ∏ i, A (σ i) i) :=
            abv.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ∏ i, u i := by
      refine Finset.sum_le_sum ?_
      intro σ _
      rw [abv.map_units_int_smul, abv.map_prod, ← Equiv.prod_comp σ u]
      exact Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun i _ => hu (σ i) i)
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- The numerical condition passed to the prime estimate. -/
theorem det_estimate {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ} {R : ℕ}
    (hmin : Minimal v n) (hne : (sample v n).det ≠ 0)
    (hperiod : ∀ p : ℕ, p.Prime → R < p → ∀ i j, (p : ℤ) ∣ v (i + p) j - v i j)
    (u : Fin d → ℝ) (hu : ∀ i j, |(v (n i) j : ℝ)| ≤ u i) :
    (∏ i, ∏ p ∈ (range (n i + 1)).filter (fun p => p.Prime ∧ R < p), (p : ℝ)) ≤
      (d.factorial : ℝ) * ∏ i, u i := by
  have hdvd := primorial_dvd_det hmin hperiod
  have hlo := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
  have hlo' := (Int.cast_le (R := ℝ)).mpr hlo
  rw [Int.cast_abs] at hlo'
  simp only [Int.cast_prod, Int.cast_natCast] at hlo'
  apply hlo'.trans
  rw [show ((sample v n).det : ℝ) = _ from
    (Int.castRingHom ℝ).map_det (sample v n)]
  exact det_abs_le _ u hu

end RankDet
end Ruzsa
end

-- ================================================================
-- Ruzsa.Primes
-- ================================================================
section

/-!
Prime-product estimates for the finite rank argument.
The only asymptotic prime input is mathlib's `Nat.tendsto_log_primorial_div_atTop`.
-/

open Finset Filter

namespace Ruzsa

theorem log_primorial_eq (n : ℕ) :
    Real.log (primorial n) =
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log p := by
  rw [primorial, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

theorem log_primorial_nonneg (n : ℕ) : 0 ≤ Real.log (primorial n) := by
  exact Real.log_nonneg (by exact_mod_cast (primorial_pos n))

theorem log_primorial_upper (n : ℕ) :
    Real.log (primorial n) ≤ Real.log 4 * n := by
  have h : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hp : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  simpa only [Real.log_pow, mul_comm] using Real.log_le_log hp h

theorem log_primorial_lower_eventually (u : ℝ) (hu : u < 1) :
    ∀ᶠ n : ℕ in atTop, u * n ≤ Real.log (primorial n) := by
  filter_upwards [Nat.tendsto_log_primorial_div_atTop.eventually_const_lt hu,
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  exact ((lt_div_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n)).mp hn).le

theorem log_primorial_lower (u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, u * n ≤ Real.log (primorial n) + A := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (log_primorial_lower_eventually u hu)
  refine ⟨u * N, by positivity, ?_⟩
  intro n
  rcases le_total N n with h|h
  · exact (hN n h).trans (le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hu0).trans
      (le_add_of_nonneg_left (log_primorial_nonneg n))

theorem prime_tail_pos (R n : ℕ) :
    0 < ∏ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ R < p), (p : ℝ) := by
  refine Finset.prod_pos ?_
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos

theorem log_primorial_le_tail (R n : ℕ) :
    Real.log (primorial n) ≤
      Real.log (∏ p ∈ (Finset.range (n+1)).filter
        (fun p => p.Prime ∧ R < p), (p : ℝ)) + Real.log (primorial R) := by
  rw [log_primorial_eq n, log_primorial_eq R, Real.log_prod (f := fun p : ℕ => (p : ℝ))
    (fun p hp => (show 0 < (p : ℝ) by
      exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos).ne')]
  let s := (Finset.range (n+1)).filter Nat.Prime
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun p => R < p)
    (fun p => Real.log (p : ℝ))
  rw [show s.filter (fun p => R < p) =
      (Finset.range (n+1)).filter (fun p => p.Prime ∧ R < p) by
        ext p; simp [s, and_assoc]] at hsplit
  refine hsplit.symm.le.trans (add_le_add le_rfl ?_)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpm,hpR⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (mem_filter.mp hpm).2⟩
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

/-- A quadratic cost for any list of distinct nonnegative labels. -/
theorem rank_card_bound {d : ℕ} (n : Fin d → ℕ) (hn : Function.Injective n) :
    d*d ≤ 4 * (∑ i, n i) + 1 := by
  classical
  let m := d / 2
  let s := Finset.univ.filter (fun i : Fin d => n i < m)
  have hs : s.card ≤ m := by
    have h : s.card ≤ (Finset.range m).card := by
      apply Finset.card_le_card_of_injOn n _ hn.injOn
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    simpa using h
  have htotal : d * m ≤ (∑ i, n i) + m * m := by
    calc
      d*m = ∑ _i : Fin d, m := by simp
      _ ≤ ∑ i, (n i + if n i < m then m else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs <;> omega
      _ = (∑ i, n i) + s.card * m := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp [s]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  have hm : d = 2 * m ∨ d = 2 * m + 1 := by omega
  rcases hm with h|h <;> nlinarith

private theorem rank_log_factorial (a : ℝ) (ha : 0 < a) (d : ℕ) :
    Real.log (d.factorial : ℝ) ≤
      a * d * d + |Real.log a| * d := by
  rcases Nat.eq_zero_or_pos d with hd|hd
  · simp [hd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog : Real.log d ≤ a * d + |Real.log a| := by
    have h := Real.log_le_sub_one_of_pos (mul_pos ha hd')
    rw [Real.log_mul ha.ne' hd'.ne'] at h
    linarith [neg_le_abs (Real.log a)]
  have hpow : (d.factorial : ℝ) ≤ (d : ℝ)^d := by
    exact_mod_cast Nat.factorial_le_pow d
  have hp : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  calc
    Real.log (d.factorial : ℝ) ≤ Real.log ((d : ℝ)^d) := Real.log_le_log hp hpow
    _ = d * Real.log d := Real.log_pow _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog hd'.le]

private theorem rank_real_bound {u t C : ℝ} (htu : t < u) :
    ∃ K : ℕ, ∀ {d R S : ℝ}, 1 ≤ d → 1 ≤ R → d*d ≤ 4*S+1 →
       u*S ≤ t*S + C*R*d + ((u-t)/16)*d*d → S ≤ (K : ℝ)*R*R := by
  let B : ℝ := 4*(|C|+u-t)/(u-t)
  have hB : 0 < B := by
    apply div_pos
    · linarith [abs_nonneg C]
    · linarith
  have hBeq : (u-t)*B = 4*(|C|+u-t) := by
    dsimp [B]
    field_simp
  obtain ⟨K,hK⟩ := exists_nat_gt (B*(4*B+1))
  refine ⟨K, ?_⟩
  intro d R S hd hR hdim hineq
  have hd0 : 0 < d := by linarith
  have hR0 : 0 < R := by linarith
  have hRd : 1 ≤ R*d := one_le_mul_of_one_le_of_one_le hR hd
  have hsmall : S ≤ B*R*d := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < u-t)).mp
    nlinarith [mul_le_mul_of_nonneg_left hdim (by linarith : 0 ≤ u-t),
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ R*d),
      mul_le_mul_of_nonneg_right hRd (by linarith : 0 ≤ u-t),
      congrArg (fun x : ℝ => x*R*d) hBeq, mul_nonneg (abs_nonneg C) (show 0 ≤ R*d by positivity)]
  have hdR : d ≤ (4*B+1)*R := by
    apply (mul_le_mul_iff_left₀ hd0).mp
    nlinarith [hsmall, hRd]
  calc
    S ≤ B*R*d := hsmall
    _ ≤ B*R*((4*B+1)*R) := mul_le_mul_of_nonneg_left hdR (by positivity)
    _ = (B*(4*B+1))*R*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK.le hR0.le) hR0.le

/-- A size bound for a nonzero minor subject to the prime divisibilities. -/
theorem rank_numeric (t C : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ K : ℕ, ∀ {d R : ℕ}, 1 ≤ R → ∀ n : Fin d → ℕ, Function.Injective n →
    (∏ i, (∏ p ∈ (Finset.range (n i + 1)).filter
      (fun p => p.Prime ∧ R < p), (p : ℝ))) ≤
      (Nat.factorial d : ℝ) * ∏ i, Real.exp (C * R + t * n i) →
      ∑ i, n i ≤ K * R * R := by
  let u := (1+t)/2
  have htu : t < u := by dsimp [u]; linarith
  have hu : u < 1 := by dsimp [u]; linarith
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  obtain ⟨A,hA,hAall⟩ := log_primorial_lower u hu0 hu
  let a := (u-t)/16
  have ha : 0 < a := by dsimp [a]; linarith
  let B := C + Real.log 4 + A + |Real.log a|
  obtain ⟨K,hK⟩ := rank_real_bound (C:=B) htu
  refine ⟨K, ?_⟩
  intro d R hR n hn hdet
  rcases Nat.eq_zero_or_pos d with hd|hd
  · subst d; simp
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  let f (i : Fin d) := ∏ p ∈ (Finset.range (n i + 1)).filter
      (fun p => p.Prime ∧ R < p), (p : ℝ)
  have hfp (i : Fin d) : 0 < f i := prime_tail_pos R (n i)
  have hbound : u*(∑ i, (n i : ℝ)) ≤ (∑ i, Real.log (f i)) +
      d * (Real.log 4 * R + A) := by
    calc
      _ = ∑ i, u * n i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, (Real.log (f i) + (Real.log 4 * R + A)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := log_primorial_le_tail R (n i)
        change Real.log (primorial (n i)) ≤ Real.log (f i) + Real.log (primorial R) at h
        linarith [hAall (n i), log_primorial_upper R]
      _ = _ := by simp [Finset.sum_add_distrib, mul_add]
  have hdetlog := Real.log_le_log (Finset.prod_pos (fun i _ => hfp i)) hdet
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [Real.log_prod (fun i _ => (hfp i).ne'), Real.log_mul hfac.ne'
      (Finset.prod_pos (fun i _ => Real.exp_pos _)).ne',
      Real.log_prod (fun i _ => (Real.exp_pos _).ne')] at hdetlog
  simp only [Real.log_exp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hdetlog
  have hdimb : (d:ℝ)*d ≤ 4*(∑ i, (n i : ℝ))+1 := by
    exact_mod_cast rank_card_bound n hn
  have hfacb := rank_log_factorial a ha d
  have hineq : u*(∑ i, (n i : ℝ)) ≤ t*(∑ i, (n i : ℝ)) + B*R*d + a*d*d := by
    have hnn : 0 ≤ A + |Real.log a| := by positivity
    have hR' := mul_le_mul_of_nonneg_right hR1 (mul_nonneg hnn (show (0:ℝ) ≤ d by positivity))
    dsimp [B]
    nlinarith
  have h := hK hd1 hR1 hdimb hineq
  exact_mod_cast h

end Ruzsa
end

-- ================================================================
-- Ruzsa.Rank
-- ================================================================
section

/-!
A uniform prefix detects all column relations.  Start with a basis of
columns of a finite truncation, then minimize the sum of the sampled row
indices.  Cramer's rule shows that every possible first nonzero index is
one of the sampled indices.  The simultaneous forward shifts force many
such indices if the first one was late.
-/

namespace Ruzsa
open Finset Matrix
namespace RankDet

variable {ι : Type} [Fintype ι] {d M : ℕ}

/-- Restrict a column to the first M rows, with rational coefficients. -/
def trunc (f : ι → ℕ → ℤ) (M : ℕ) (i : ι) (m : Fin M) : ℚ := f i m

/-- Select finitely many columns spanning the same space, and a nonsingular
minor on those columns.  The chosen row indices have minimal total sum. -/
lemma choose_minor (f : ι → ℕ → ℤ) (M : ℕ) :
    ∃ (d : ℕ) (b : Fin d → ι) (n : Fin d → ℕ),
      (∀ i, n i < M) ∧
      Submodule.span ℚ (Set.range (trunc f M ∘ b)) =
        Submodule.span ℚ (Set.range (trunc f M)) ∧
      (sample (fun k i => f (b i) k) n).det ≠ 0 ∧
      Minimal (fun k i => f (b i) k) n := by
  classical
  obtain ⟨α,a,ha,hspan,hlin⟩ := exists_linearIndependent' ℚ (trunc f M)
  let : Finite α := Finite.of_injective a ha
  let : Fintype α := Fintype.ofFinite _
  let d := Fintype.card α
  let e : Fin d ≃ α := (Fintype.equivFin α).symm
  let b := a ∘ e
  have hs : Submodule.span ℚ (Set.range (trunc f M ∘ b)) =
      Submodule.span ℚ (Set.range (trunc f M)) := by
    rw [show trunc f M ∘ b = (trunc f M ∘ a) ∘ e from rfl, e.surjective.range_comp]
    exact hspan
  let A : Matrix (Fin M) (Fin d) ℚ := Matrix.of (fun i j => trunc f M (b j) i)
  have hli : LinearIndependent ℚ A.col := hlin.comp e e.injective
  obtain ⟨β,k,hk,hks,hki⟩ := exists_linearIndependent' ℚ A.row
  let : Finite β := Finite.of_injective k hk
  let : Fintype β := Fintype.ofFinite _
  have hcard : Fintype.card β = d := by
    rw [← finrank_span_eq_card hki, hks, A.finrank_span_range_row,
      ← A.finrank_span_range_col, finrank_span_eq_card hli, Fintype.card_fin]
  let e' : Fin d ≃ β := (Fintype.equivFinOfCardEq hcard).symm
  let v (m : ℕ) (i : Fin d) := f (b i) m
  let n₀ (i : Fin d) : ℕ := k (e' i)
  have hnd : (sample v n₀).det ≠ 0 := by
    let Y := (Int.castRingHom ℚ).mapMatrix (sample v n₀)
    have hY : LinearIndependent ℚ Y.row := hki.comp e' e'.injective
    have hinv : IsUnit Y.det :=
      (Matrix.isUnit_iff_isUnit_det Y).mp (Matrix.linearIndependent_row_iff_isUnit.mp hY)
    intro hz
    apply hinv.ne_zero
    rw [show Y.det = _ from ((Int.castRingHom ℚ).map_det (sample v n₀)).symm,
      hz, map_zero]
  have ex : ∃ s : ℕ, ∃ n : Fin d → ℕ,
      (∀ i, n i < M) ∧ (sample v n).det ≠ 0 ∧ (∑ i, n i) = s :=
    ⟨_, n₀, fun i => (k (e' i)).isLt, hnd, rfl⟩
  obtain ⟨n,hn,hne,heq⟩ := Nat.find_spec ex
  refine ⟨d,b,n,hn,hs,hne,?_⟩
  intro m hm hlt
  by_contra h
  exact Nat.find_min ex (heq ▸ hlt) ⟨m,fun i => lt_of_le_of_lt (hm i) (hn i),h,rfl⟩

/-- A sampled row must occur whenever a linear combination has its first
nonzero value there. -/
lemma first_in_sample {v : ℕ → Fin d → ℤ} {n : Fin d → ℕ}
    (hn : ∀ i, n i < M) (hne : (sample v n).det ≠ 0) (hmin : Minimal v n)
    (x : Fin M → ℚ)
    (hx : x ∈ Submodule.span ℚ (Set.range (fun j : Fin d => fun i : Fin M => (v i j : ℚ))))
    (l : Fin M) (hz : ∀ j : Fin M, j < l → x j = 0) (hxne : x l ≠ 0) :
    ∃ i, n i = l.val := by
  classical
  let A := sample v n
  let W (i : Fin d) := (A.updateRow i (v l.val)).det
  let s (i : Fin d) : Fin M := ⟨n i,hn i⟩
  have hcr : (A.det : ℚ) * x l = ∑ i, (W i : ℚ) * x (s i) := by
    clear hz hxne
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      have h := congrFun (Matrix.mulVec_cramer Aᵀ (v l.val)) j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
        Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h
      change (A.det : ℚ) * (v l.val j : ℚ) = ∑ i, (W i : ℚ) * (A i j : ℚ)
      simp only [W]
      rw [show (A.det : ℚ) * (v l.val j : ℚ) = ((A.det * v l.val j : ℤ) : ℚ) by simp]
      rw [← h, Int.cast_sum]
      exact sum_congr rfl (fun i _ => by rw [Int.cast_mul, mul_comm])
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply, mul_add, sum_add_distrib, ha, hb]
    | smul c a _ ha =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ha, mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
  by_contra! hnone
  have hzero (i : Fin d) : (W i : ℚ) * x (s i) = 0 := by
    rcases lt_or_gt_of_ne (hnone i) with h | h
    · rw [hz (s i) (show n i < l.val from h),mul_zero]
    · let m := Function.update n i l.val
      have hm : ∀ j, m j ≤ n j := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa [m] using h.le
        · simp [m,hj]
      have hlt : (∑ j, m j) < ∑ j, n j :=
        Finset.sum_lt_sum (fun j _ => hm j) ⟨i,mem_univ _,by simpa [m] using h⟩
      have he : A.updateRow i (v l.val) = sample v m := by
        ext j k
        by_cases hj : j = i
        · subst j
          simp [sample,m]
        · simp [A,sample,m,hj]
      have hwi : W i = 0 := by
        unfold W
        rw [he, hmin m hm hlt]
      rw [hwi,Int.cast_zero,zero_mul]
  have hnz : (A.det : ℚ) ≠ 0 := by exact_mod_cast hne
  exact mul_ne_zero hnz hxne (hcr.trans (Finset.sum_eq_zero fun i _ => hzero i))

end RankDet

open RankDet

/-- In an integer family satisfying prime-period congruences outside the
initial cut R, all rational linear relations are detected by K R rows.
The constant K is independent of the number of columns. -/
theorem early_rank (t C : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {R : ℕ}, 1 ≤ R →
      ∀ f : ι → ℕ → ℤ,
      (∀ i (p : ℕ), p.Prime → R < p → ∀ n, (p : ℤ) ∣ f i (n+p) - f i n) →
      (∀ i n, |(f i n : ℝ)| ≤ Real.exp (C * R + t * n)) →
      ∀ c : ι → ℚ, (∀ n < K * R, ∑ i, (f i n : ℚ) * c i = 0) →
      ∀ n, ∑ i, (f i n : ℚ) * c i = 0 := by
  classical
  obtain ⟨K,hK⟩ := rank_numeric t (C+t) ht ht1
  refine ⟨K+2,?_⟩
  intro ι _ R hR f hperiod hg c hz
  by_contra! hex
  let m := Nat.find hex
  have hm : ∑ i, (f i m : ℚ) * c i ≠ 0 := Nat.find_spec hex
  have hbefore (r : ℕ) (hr : r < m) : ∑ i, (f i r : ℚ) * c i = 0 :=
    not_ne_iff.mp (Nat.find_min hex hr)
  have hbig : (K+2)*R ≤ m := le_of_not_gt (fun h => hm (hz m h))
  rw [Nat.add_mul] at hbig
  let g : (ι × Fin R) → ℕ → ℤ := fun a n => f a.1 (n + a.2.val)
  obtain ⟨d,b,n,hn,hs,hne,hmin⟩ := choose_minor g (m+1)
  let v (r : ℕ) (i : Fin d) := g (b i) r
  have hper (p : ℕ) (hp : p.Prime) (hRp : R < p) (r : ℕ) (i : Fin d) :
      (p : ℤ) ∣ v (r+p) i - v r i := by
    simp only [v,g]
    rw [Nat.add_right_comm r p]
    exact hperiod _ p hp hRp _
  have hu (i j : Fin d) :
      |(v (n i) j : ℝ)| ≤ Real.exp ((C+t)*R+t*(n i)) := by
    refine (hg _ _).trans (Real.exp_le_exp.mpr ?_)
    have hbr : ((b j).2.val : ℝ) ≤ R := Nat.cast_le.mpr (b j).2.isLt.le
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hbr ht.le]
  have hsum := hK hR n (injective_indices hne) (det_estimate hmin hne hper _ hu)
  have hhit (k : Fin R) : ∃ i, n i = m - k.val := by
    let l : Fin (m+1) := ⟨m-k.val,by omega⟩
    let x : Fin (m+1) → ℚ := ∑ i, c i • trunc g (m+1) (i,k)
    have hx : x ∈ Submodule.span ℚ (Set.range (trunc g (m+1) ∘ b)) := by
      rw [hs]
      exact Submodule.sum_mem _ (fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,k),rfl⟩))
    have he (j : Fin (m+1)) : x j = ∑ i, (f i (j.val+k.val) : ℚ) * c i := by
      simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, trunc, g]
      exact sum_congr rfl (fun i _ => mul_comm _ _)
    refine first_in_sample hn hne hmin x hx l ?_ ?_
    · intro j hj
      rw [he]
      apply hbefore
      change j.val < m-k.val at hj
      omega
    · rw [he]
      change (∑ i, (f i (m-k.val + k.val) : ℚ) * c i) ≠ 0
      rwa [Nat.sub_add_cancel (show k.val ≤ m by omega)]
  choose a ha using hhit
  have hinj : Function.Injective a := by
    intro i j hij
    have h := congrArg n hij
    rw [ha i,ha j] at h
    exact Fin.ext (by omega)
  have hlow : R * (m-R) ≤ ∑ i, n i := by
    calc
      _ = ∑ _k : Fin R, (m-R) := by simp
      _ ≤ ∑ k, n (a k) := by
        refine sum_le_sum ?_
        intro k _
        rw [ha]
        omega
      _ = ∑ i ∈ univ.image a, n i := (sum_image hinj.injOn).symm
      _ ≤ ∑ i, n i := sum_le_sum_of_subset (subset_univ _)
  have hlt : K*R*R < R*(m-R) := by
    rw [Nat.mul_comm R (m-R)]
    exact Nat.mul_lt_mul_of_pos_right (show K*R < m-R by omega) hR
  exact (not_lt_of_ge (hlow.trans hsum)) hlt

end Ruzsa
end

-- ================================================================
-- Ruzsa.Newton
-- ================================================================
section

/-!
# Integer forward differences and the Newton expansion

A primary congruence at a prime gives divisibility of all differences of
order at least that prime. For the converse step, only finitely many
orders at each prime need to be controlled: the same cutoff and
arbitrarily large primes suffice.
-/

namespace Ruzsa

open Finset

/-- The initial forward difference of order n. -/
def newton (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((fwdDiff (1 : ℕ))^[n] a) 0

theorem newton_eq_sum (a : ℕ → ℤ) (n : ℕ) :
    newton a n = ∑ i ∈ range (n + 1), ((-1 : ℤ) ^ (n - i) * (n.choose i : ℤ)) * a i := by
  simpa only [newton, zsmul_eq_mul, smul_eq_mul, mul_one, zero_add] using
    (fwdDiff_iter_eq_sum_shift (1 : ℕ) a n 0)

theorem newton_inversion (a : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℤ) * newton a i = a n := by
  simpa only [newton, nsmul_eq_mul, smul_eq_mul, mul_one, zero_add] using
    (shift_eq_sum_fwdDiff_iter (1 : ℕ) a n 0).symm

theorem newton_of_binom_sum (b : ℕ → ℤ) (n : ℕ) :
    newton (fun m => ∑ i ∈ range (m + 1), (m.choose i : ℤ) * b i) n = b n := by
  let f : ℕ → ℤ := fun m => ∑ i ∈ range (m + 1), (m.choose i : ℤ) * b i
  change newton f n = b n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := newton_inversion f n
    change (∑ i ∈ range (n + 1), (n.choose i : ℤ) * newton f i) =
        ∑ i ∈ range (n + 1), (n.choose i : ℤ) * b i at h
    have hs : (∑ i ∈ range n, (n.choose i : ℤ) * newton f i) =
        ∑ i ∈ range n, (n.choose i : ℤ) * b i := by
      exact sum_congr rfl fun i hi => congrArg (fun x : ℤ => (n.choose i : ℤ) * x)
        (ih i (mem_range.mp hi))
    simp only [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, hs] at h
    exact add_left_cancel h

/-- The prime step at an arbitrary initial index, including the prime 2. -/
theorem prime_dvd_fwdDiff_self (a : ℕ → ℤ) {p : ℕ} (hp : p.Prime)
    (ha : ∀ k : ℕ, (p : ℤ) ∣ a (k + p) - a k) (n : ℕ) :
    (p : ℤ) ∣ ((fwdDiff (1 : ℕ))^[p] a) n := by
  let b : ℕ → ℤ := fun k => a k - a n
  have he : fwdDiff (1 : ℕ) b = fwdDiff (1 : ℕ) a := by
    funext k
    simp [b, fwdDiff]
  have hit : ((fwdDiff (1 : ℕ))^[p] b) n = ((fwdDiff (1 : ℕ))^[p] a) n := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp only [hm, Function.iterate_succ_apply, he]
  rw [← hit, fwdDiff_iter_eq_sum_shift]
  apply Finset.dvd_sum
  intro i hi
  simp only [smul_eq_mul, mul_one, b]
  by_cases hzero : i = 0
  · simp [hzero]
  by_cases heq : i = p
  · subst i
    exact dvd_mul_of_dvd_right (ha n) _
  have hlt : i < p := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) heq
  have hd : (p : ℤ) ∣ (p.choose i : ℤ) := by
    exact_mod_cast hp.dvd_choose_self hzero hlt
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

theorem prime_dvd_fwdDiff (a : ℕ → ℤ) {p n : ℕ} (hp : p.Prime)
    (ha : ∀ k : ℕ, (p : ℤ) ∣ a (k + p) - a k) (hn : p ≤ n) (k : ℕ) :
    (p : ℤ) ∣ ((fwdDiff (1 : ℕ))^[n] a) k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => exact prime_dvd_fwdDiff_self a hp ha k
  | succ n hn ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_sub (ih (k + 1)) (ih k)

theorem prime_dvd_newton (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n + p) - a n)
    {p n : ℕ} (hp : p.Prime) (hn : p ≤ n) : (p : ℤ) ∣ newton a n :=
  prime_dvd_fwdDiff a hp (ha p hp) hn 0

/-- Uniform finite intervals d ≤ n < p suffice; nothing is required at n ≥ p. -/
theorem newton_zero_of_infinite_primes (a : ℕ → ℤ) (d : ℕ)
    (h : Set.Infinite {p : ℕ | p.Prime ∧
      ∀ n : ℕ, d ≤ n → n < p → (p : ℤ) ∣ newton a n}) :
    ∀ n : ℕ, d ≤ n → newton a n = 0 := by
  intro n hn
  by_contra hne
  obtain ⟨p, hp, hgt⟩ := h.exists_gt (max n (newton a n).natAbs)
  have hd := hp.2 n hn ((le_max_left _ _).trans_lt hgt)
  have hd' : p ∣ (newton a n).natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hd)
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd'
  exact (not_lt_of_ge hle) ((le_max_right _ _).trans_lt hgt)

/-- Explicit polynomial interpolation once the initial differences terminate. -/
theorem polynomial_of_eventually_newton_zero (a : ℕ → ℤ)
    (h : ∃ D : ℕ, ∀ n : ℕ, D ≤ n → newton a n = 0) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  obtain ⟨D, hD⟩ := h
  let F : ℕ → Polynomial ℚ := fun i =>
    descPochhammer ℚ i * Polynomial.C ((newton a i : ℚ) / (i.factorial : ℚ))
  refine ⟨∑ i ∈ range D, F i, ?_⟩
  intro n
  have hf (i : ℕ) : (F i).eval (n : ℚ) = (n.choose i : ℚ) * (newton a i : ℚ) := by
    simp only [F, Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_choose_eq_descPochhammer_div]
    ring
  rw [Polynomial.eval_finsetSum]
  simp_rw [hf]
  have hs : (∑ i ∈ range D, (n.choose i : ℚ) * (newton a i : ℚ)) =
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * (newton a i : ℚ) := by
    rcases le_total D (n + 1) with hle | hle
    · refine sum_subset (range_mono hle) ?_
      intro i _ hi
      simp [hD i (Nat.le_of_not_lt (mt mem_range.mpr hi))]
    · symm
      refine sum_subset (range_mono hle) ?_
      intro i _ hi
      have hlt : n < i := Nat.le_of_not_lt (mt mem_range.mpr hi)
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hs]
  exact_mod_cast newton_inversion a n

theorem polynomial_of_infinite_primes (a : ℕ → ℤ) (d : ℕ)
    (h : Set.Infinite {p : ℕ | p.Prime ∧
      ∀ n : ℕ, d ≤ n → n < p → (p : ℤ) ∣ newton a n}) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) :=
  polynomial_of_eventually_newton_zero a ⟨d, newton_zero_of_infinite_primes a d h⟩

end Ruzsa
end

-- ================================================================
-- Ruzsa.Columns
-- ================================================================
section

/-!
# The columns of the Newton series

After dropping the first R rows, a column is the Newton transform of
a shifted forward difference of a binomially weighted sequence.
-/

namespace Ruzsa

open Finset

/-- The coefficient in row n of the column with shift i and order j. -/
def colEntry (a : ℕ → ℤ) (i j n : ℕ) : ℤ :=
  if i ≤ n then ((n - i).choose j : ℤ) * newton a (n - i) else 0

theorem column_coeff (a : ℕ → ℤ) (i j n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ i * bop j (PowerSeries.mk (newton a))) =
      colEntry a i j n := by
  simp only [PowerSeries.coeff_X_pow_mul', coeff_bop, PowerSeries.coeff_mk, colEntry]

private def colWeight (a : ℕ → ℤ) (j n : ℕ) : ℤ :=
  (n.choose j : ℤ) * ((fwdDiff (1 : ℕ))^[j] a) (n - j)

private theorem col_newton_iter (a : ℕ → ℤ) (s n : ℕ) :
    newton ((fwdDiff (1 : ℕ))^[s] a) n = newton a (s+n) := by
  rw [Nat.add_comm s n]
  simp only [newton, Function.iterate_add_apply]

private theorem colWeight_sum (a : ℕ → ℤ) (j n : ℕ) :
    colWeight a j n =
      ∑ k ∈ range (n+1), (n.choose k : ℤ) * ((k.choose j : ℤ) * newton a k) := by
  by_cases h : j ≤ n
  · let b := (fwdDiff (1 : ℕ))^[j] a
    have hpre : (∑ k ∈ range j, (n.choose k : ℤ) * ((k.choose j : ℤ) * newton a k)) = 0 := by
      exact sum_eq_zero fun k hk => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
    rw [show n+1 = j+(n-j+1) by omega, sum_range_add, hpre, zero_add]
    change (n.choose j : ℤ) * b (n-j) = _
    rw [← newton_inversion b (n-j), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hc : (n.choose (j+k) : ℤ) * ((j+k).choose j : ℤ) =
        (n.choose j : ℤ) * ((n-j).choose k : ℤ) := by
      exact_mod_cast (show n.choose (j+k) * (j+k).choose j = n.choose j * (n-j).choose k by
        rw [Nat.choose_mul (Nat.le_add_right j k), Nat.add_sub_cancel_left])
    rw [← mul_assoc, ← mul_assoc, hc, col_newton_iter]
  · have hn : n < j := by omega
    rw [colWeight, Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, zero_mul]
    symm
    refine sum_eq_zero fun k hk => ?_
    have hkj : k < j := by have := mem_range.mp hk; omega
    simp [Nat.choose_eq_zero_of_lt hkj]

private theorem newton_colWeight (a : ℕ → ℤ) (j n : ℕ) :
    newton (colWeight a j) n = (n.choose j : ℤ) * newton a n := by
  rw [show colWeight a j =
      (fun m => ∑ k ∈ range (m+1), (m.choose k : ℤ) * ((k.choose j : ℤ) * newton a k))
        from funext (colWeight_sum a j)]
  exact newton_of_binom_sum (fun k => (k.choose j : ℤ) * newton a k) n

private def colSource (a : ℕ → ℤ) (R i j : ℕ) : ℕ → ℤ :=
  (fwdDiff (1 : ℕ))^[R-i] (colWeight a j)

private theorem newton_colSource (a : ℕ → ℤ) {R i : ℕ} (hi : i ≤ R) (j n : ℕ) :
    newton (colSource a R i j) n = colEntry a i j (R + n) := by
  rw [colSource, col_newton_iter, newton_colWeight, colEntry, ite_eq_left (by omega),
    show R+n-i=R-i+n by omega]

private theorem col_diff_mod {p : ℕ} {a : ℕ → ℤ}
    (h : ∀ n : ℕ, a n ≡ a (n+p) [ZMOD (p : ℤ)]) (s n : ℕ) :
    ((fwdDiff (1 : ℕ))^[s] a) n ≡ ((fwdDiff (1 : ℕ))^[s] a) (n+p) [ZMOD (p : ℤ)] := by
  induction s generalizing n with
  | zero => exact h n
  | succ s ih =>
    simp only [Function.iterate_succ_apply', fwdDiff]
    rw [show n+p+1=n+1+p by omega]
    exact (ih (n+1)).sub (ih n)

private theorem col_choose_mod {p j : ℕ} (hp : p.Prime) (hj : j < p) (n : ℕ) :
    (n.choose j : ℤ) ≡ ((n+p).choose j : ℤ) [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h (k : ℕ) : (k.choose j : ℤ) ≡ ((k%p).choose j : ℤ) [ZMOD (p : ℤ)] := by
    simpa only [Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.choose_zero_right, Nat.cast_one,
      mul_one] using (Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := k) (k := j))
  exact (h n).trans (by simpa only [Nat.add_mod_right] using (h (n+p)).symm)

private theorem colSource_primary (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    {R i j p : ℕ} (hj : j ≤ R) (hp : p.Prime) (hRp : R < p) (n : ℕ) :
    (p : ℤ) ∣ colSource a R i j (n+p) - colSource a R i j n := by
  rw [← Int.modEq_iff_dvd]
  apply col_diff_mod (s := R-i) (a := colWeight a j)
  intro m
  have hc := col_choose_mod hp (hj.trans_lt hRp) m
  unfold colWeight
  by_cases h : j ≤ m
  · rw [show m+p-j=m-j+p by omega]
    exact hc.mul (col_diff_mod (fun n => Int.modEq_iff_dvd.mpr (ha p hp n)) j (m-j))
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero, zero_mul]
    rw [Nat.choose_eq_zero_of_lt (not_le.mp h), Nat.cast_zero] at hc
    exact (by simpa only [zero_mul] using hc.mul (Int.ModEq.refl
      (((fwdDiff (1 : ℕ))^[j] a) (m+p-j))))

private theorem col_diff_bound {a : ℕ → ℤ} {B t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t * n)) (s n : ℕ) :
    |(((fwdDiff (1 : ℕ))^[s] a) n : ℝ)| ≤
      Real.exp (B + (1+t)*s + t*n) := by
  induction s generalizing n with
  | zero => simpa using hg n
  | succ s ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, Int.cast_sub]
    refine (abs_sub ..).trans ((add_le_add (ih (n+1)) (ih n)).trans ?_)
    have hstep : Real.exp (B + (1 + t) * s + t * n) ≤
        Real.exp (B + (1 + t) * s + t * ((n+1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    refine (add_le_add le_rfl hstep).trans ?_
    rw [← two_mul]
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    exact le_of_eq (by ring)

private theorem col_choose_bound (n j : ℕ) {d : ℝ} (hd : 0 < d) :
    (n.choose j : ℝ) ≤ Real.exp (d*n + |Real.log d| * j) := by
  by_cases hj : j ≤ n
  · have hc : d^j * (n.choose j : ℝ) ≤ (d+1)^n := by
      rw [add_pow]
      simp only [one_pow, mul_one]
      exact single_le_sum (f := fun i => d^i * (n.choose i : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
    have h : d^j * (n.choose j : ℝ) ≤ Real.exp d ^ n :=
      hc.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp d) n)
    rw [← Real.exp_natCast_mul] at h
    apply le_of_mul_le_mul_left _ (pow_pos hd j)
    refine h.trans ?_
    conv_rhs =>
      lhs
      rw [← Real.exp_log hd, ← Real.exp_natCast_mul]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (j : ℝ) by positivity)
      (show 0 ≤ Real.log d + |Real.log d| by linarith [neg_le_abs (Real.log d)])]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hj), Nat.cast_zero]
    exact (Real.exp_pos _).le

private theorem colWeight_bound (a : ℕ → ℤ) (B t w : ℝ) (ht : 0 < t) (htw : t < w)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) (j n : ℕ) :
    |(colWeight a j n : ℝ)| ≤ Real.exp (B + (1+t+|Real.log (w-t)|)*j + w*n) := by
  unfold colWeight
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul (col_choose_bound n j (sub_pos.mpr htw))
    (col_diff_bound ht.le hg j (n-j)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn : ((n-j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
  linarith [mul_le_mul_of_nonneg_left hn ht.le]

private theorem colSource_bound (a : ℕ → ℤ) (B t w : ℝ) (ht : 0 < t) (htw : t < w)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) {R i j : ℕ} (hR : 1 ≤ R)
    (hj : j ≤ R) (n : ℕ) :
    |(colSource a R i j n : ℝ)| ≤
      Real.exp ((|B| + (1+t+|Real.log (w-t)|) + (1+w))*R + w*n) := by
  have hw := ht.trans htw
  refine (col_diff_bound hw.le (colWeight_bound a B t w ht htw hg j) (R-i) n).trans ?_
  apply Real.exp_le_exp.mpr
  have hB : B ≤ |B| * R :=
    (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) (by exact_mod_cast hR))
  have h1 : (1+t+|Real.log (w-t)|)*(j : ℝ) ≤ (1+t+|Real.log (w-t)|)*(R : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
  have h2 : (1+w)*((R-i : ℕ) : ℝ) ≤ (1+w)*(R : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le R i) (by positivity)
  linarith

/-- A uniform height bound for the first KR entries of any column. -/
theorem column_growth (a : ℕ → ℤ) (B t : ℝ) (ht : 0 < t)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) (K : ℕ) :
    ∃ C : ℝ, ∀ R i j n : ℕ, 1 ≤ R → n < K * R →
      |(colEntry a i j n : ℝ)| ≤ Real.exp (C * R) := by
  refine ⟨|B| + (2+t) * K, ?_⟩
  intro R i j n hR hn
  unfold colEntry
  split
  · rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hc : ((n-i).choose j : ℝ) ≤ Real.exp ((n-i : ℕ) : ℝ) := by
      simpa using col_choose_bound (n-i) j (show (0 : ℝ) < 1 by norm_num)
    refine (mul_le_mul hc (col_diff_bound ht.le hg (n-i) 0)
      (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Nat.cast_zero]
    apply Real.exp_le_exp.mpr
    have hB : B ≤ |B| * R :=
      (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) (by exact_mod_cast hR))
    have hn' : ((n-i : ℕ) : ℝ) ≤ (K : ℝ)*R := by
      exact_mod_cast (Nat.sub_le n i).trans hn.le
    linarith [mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2+t by positivity)]
  · rw [Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

private theorem col_sum_transfer {ι : Type} [Fintype ι]
    (c : ι → ℚ) (a : ι → ℕ → ℤ) (b : ℕ → ℤ) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i, (a i m : ℚ) * c i = 0) :
    ∑ i, ((∑ m ∈ range (n+1), b m * a i m : ℤ) : ℚ) * c i = 0 := by
  simp only [Int.cast_sum, Int.cast_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  rw [← mul_sum, h m (Nat.le_of_lt_succ (mem_range.mp hm)), mul_zero]

private theorem col_sum_inverse {ι : Type} [Fintype ι]
    (c : ι → ℚ) (a : ι → ℕ → ℤ) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i, (newton (a i) m : ℚ) * c i = 0) :
    ∑ i, (a i n : ℚ) * c i = 0 := by
  have hs := col_sum_transfer c (fun i => newton (a i)) (fun m => (n.choose m : ℤ)) n h
  simpa only [newton_inversion] using hs

private theorem col_sum_forward {ι : Type} [Fintype ι]
    (c : ι → ℚ) (a : ι → ℕ → ℤ) (n : ℕ)
    (h : ∀ m ≤ n, ∑ i, (a i m : ℚ) * c i = 0) :
    ∑ i, (newton (a i) n : ℚ) * c i = 0 := by
  simp only [newton_eq_sum]
  exact col_sum_transfer c a (fun m => (-1 : ℤ) ^ (n-m) * (n.choose m : ℤ)) n h

/-- Linear dependence of finitely many columns is detected in a prefix
whose length grows linearly in the largest shift or order. -/
theorem column_rank (a : ℕ → ℤ) (B t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) :
    ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {R : ℕ}, 1 ≤ R → ∀ i j : ι → ℕ,
      (∀ k, i k ≤ R) → (∀ k, j k ≤ R) → ∀ c : ι → ℚ,
      (∀ n < K * R, ∑ k, (colEntry a (i k) (j k) n : ℚ) * c k = 0) →
      ∀ n, ∑ k, (colEntry a (i k) (j k) n : ℚ) * c k = 0 := by
  let w := (t+1)/2
  have htw : t < w := by unfold w; linarith
  have hw : w < 1 := by unfold w; linarith
  let C := |B| + (1+t+|Real.log (w-t)|) + (1+w)
  obtain ⟨K, hK⟩ := early_rank w C (ht.trans htw) hw
  refine ⟨K+1, ?_⟩
  intro ι hι R hR i j hi hj c hpre
  let f : ι → ℕ → ℤ := fun k => colSource a R (i k) (j k)
  have hrow (k : ι) (m : ℕ) :
      newton (f k) m = colEntry a (i k) (j k) (R+m) :=
    newton_colSource a (hi k) (j k) m
  have hsrc : ∀ n, ∑ k, (f k n : ℚ) * c k = 0 := by
    apply hK hR f (fun k p hp hRp n => colSource_primary a ha (hj k) hp hRp n)
      (fun k n => colSource_bound a B t w ht htw hg hR (hj k) n) c
    intro n hn
    apply col_sum_inverse
    intro m hm
    simp only [hrow]
    exact hpre (R+m) (by rw [Nat.add_mul, one_mul]; omega)
  intro n
  by_cases hn : R ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [← hrow]
    exact col_sum_forward c f m (fun l _ => hsrc l)
  · exact hpre n (by rw [Nat.add_mul, one_mul]; omega)


/-- Any fixed iterate of Euler differentiation is a short jet once the
allowed order and coefficients are large enough. -/
theorem theta_short (g : PowerSeries ℤ) (i : ℕ) :
    ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g) := by
  obtain ⟨b, hb⟩ := exists_newton_int ((Polynomial.X : Polynomial ℚ)^i) i (by simp)
    (fun n => ⟨(n : ℤ)^i, by simp⟩)
  let c : Fin (i+1) → ℤ := fun j => b j.val
  have hb' (n : ℕ) : (n : ℤ)^i = ∑ j : Fin (i+1), c j * (n.choose j.val : ℤ) := by
    have h := congrArg (Polynomial.eval (n : ℚ)) hb
    rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at h
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      binomPoly_eval_nat] at h
    exact_mod_cast h
  have hθ (d n : ℕ) : PowerSeries.coeff n (theta^[d] g) = (n : ℤ)^d * PowerSeries.coeff n g := by
    induction d with
    | zero => simp
    | succ d ih => rw [Function.iterate_succ_apply', coeff_theta, ih, pow_succ', mul_assoc]
  refine ⟨max i (∑ j, (c j).natAbs), ?_⟩
  intro L hL
  refine ⟨i, (le_max_left ..).trans hL, c, ?_, ?_⟩
  · intro j
    refine le_trans ?_ ((le_max_right ..).trans hL)
    exact single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  · ext n
    rw [hθ, hb', sum_mul, map_sum]
    apply sum_congr rfl
    intro j _
    rw [PowerSeries.coeff_intCast_mul, coeff_bop, Int.cast_id, mul_assoc]

/-- Expand a shifted short jet without changing the coefficient ring. -/
private theorem col_short_coeff (a : ℕ → ℤ) (l n d : ℕ) (b : Fin (d+1) → ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ l *
      (∑ j, (b j : PowerSeries ℤ) * bop j.val (PowerSeries.mk (newton a)))) =
      ∑ j, b j * colEntry a l j.val n := by
  rw [mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm, PowerSeries.coeff_intCast_mul, column_coeff, Int.cast_id]


/-- Control of all shifted short jets follows from the column estimate and
the reduction to the inverse Newton transform. -/
theorem controlled_of_primary (a : ℕ → ℤ) (B t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) :
    Controlled (PowerSeries.mk (newton a)) := by
  classical
  constructor
  · obtain ⟨K,hK⟩ := column_rank a B t ht ht1 ha hg
    refine ⟨K, ?_⟩
    intro ι hι R hR f hf l hl c hz
    unfold ShortJet at hf
    choose d hd hdb using hf
    choose b hb hfb using hdb
    have hexp (n : ℕ) :
        (∑ i, c i * PowerSeries.coeff n (PowerSeries.X ^ l i * f i)) =
          ∑ k : (i : ι) × Fin (d i + 1),
            colEntry a (l k.1) k.2.val n * (c k.1 * b k.1 k.2) := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [hfb i, col_short_coeff, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have hrank := hK (ι := (i : ι) × Fin (d i + 1)) hR
      (fun k => l k.1) (fun k => k.2.val) (fun k => hl k.1)
      (fun k => (Nat.le_of_lt_succ k.2.isLt).trans (hd k.1))
      (fun k => ((c k.1 * b k.1 k.2 : ℤ) : ℚ)) (by
        intro n hn
        have h := (hexp n).symm.trans (hz n hn)
        exact_mod_cast h)
    ext n
    simp only [map_sum, map_zero, PowerSeries.coeff_intCast_mul, Int.cast_id]
    rw [hexp]
    exact_mod_cast hrank n
  · intro K
    obtain ⟨C,hC⟩ := column_growth a B t ht hg K
    obtain ⟨M,hM⟩ := exists_nat_gt (C + 2)
    refine ⟨M, ?_⟩
    intro R hR u hu l _ n hn
    obtain ⟨d,hd,b,hb,rfl⟩ := hu
    rw [col_short_coeff, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (d+1), (R : ℝ) * Real.exp (C * R) := by
        refine sum_le_sum fun j _ => ?_
        rw [Int.cast_mul, abs_mul]
        have hbj : |(b j : ℝ)| ≤ R := by
          have h : ((b j).natAbs : ℝ) ≤ R := by exact_mod_cast hb j
          simpa only [Nat.cast_natAbs, Int.cast_abs] using h
        exact mul_le_mul hbj (hC R l j.val n hR hn) (abs_nonneg _) (by positivity)
      _ = ((d+1 : ℕ) : ℝ) * ((R : ℝ) * Real.exp (C * R)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ Real.exp R * (Real.exp R * Real.exp (C * R)) := by
        have h1 : ((d+1 : ℕ) : ℝ) ≤ Real.exp R := by
          push_cast
          exact (add_le_add_left (by exact_mod_cast hd) 1).trans (Real.add_one_le_exp _)
        have h2 : (R : ℝ) ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp ((M : ℝ) * R) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (α := ℝ) R)]

end Ruzsa
end

-- ================================================================
-- Ruzsa.Theta
-- ================================================================
section

/-! Euler differentiation and its integral divided powers on formal series. -/

noncomputable section
namespace Ruzsa

theorem theta_eq_X_derivative (g : PowerSeries ℤ) :
    theta g = PowerSeries.X * PowerSeries.derivative g := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_theta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      Nat.cast_succ, mul_comm]

@[simp] theorem theta_zero : theta 0 = 0 := by
  simp [theta_eq_X_derivative]

@[simp] theorem theta_one : theta 1 = 0 := by
  rw [theta_eq_X_derivative, PowerSeries.derivative_one, mul_zero]

@[simp] theorem theta_natCast (n : ℕ) : theta (n : PowerSeries ℤ) = 0 := by
  rw [theta_eq_X_derivative, Derivation.map_natCast, mul_zero]

@[simp] theorem theta_intCast (c : ℤ) : theta (c : PowerSeries ℤ) = 0 := by
  rw [theta_eq_X_derivative, Derivation.map_intCast, mul_zero]

@[simp] theorem theta_add (f g : PowerSeries ℤ) :
    theta (f + g) = theta f + theta g := by
  simp only [theta_eq_X_derivative, map_add, mul_add]

@[simp] theorem theta_sub (f g : PowerSeries ℤ) :
    theta (f - g) = theta f - theta g := by
  simp only [theta_eq_X_derivative, map_sub, mul_sub]

theorem theta_mul (f g : PowerSeries ℤ) :
    theta (f * g) = theta f * g + f * theta g := by
  simp only [theta_eq_X_derivative, Derivation.leibniz, smul_eq_mul]
  ring

@[simp] theorem theta_polynomial (q : Polynomial ℤ) :
    theta (q : PowerSeries ℤ) =
      ((Polynomial.X * Polynomial.derivative q : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [theta_eq_X_derivative, PowerSeries.derivative_coe, Polynomial.coe_mul, Polynomial.coe_X]

theorem theta_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) := by
  simp only [theta_eq_X_derivative, map_sum, Finset.mul_sum]

theorem theta_pow (g : PowerSeries ℤ) (n : ℕ) :
    theta (g ^ n) = (n : PowerSeries ℤ) * g ^ (n - 1) * theta g := by
  simp only [theta_eq_X_derivative, PowerSeries.derivative_pow]
  ring

theorem bop_succ (n : ℕ) (g : PowerSeries ℤ) :
    ((n + 1 : ℕ) : PowerSeries ℤ) * bop (n + 1) g =
      theta (bop n g) - (n : PowerSeries ℤ) * bop n g := by
  ext k
  simp only [PowerSeries.coeff_natCast_mul, coeff_bop, map_sub, coeff_theta]
  by_cases h : n ≤ k
  · have hk := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq k n)
    simp only [Nat.cast_mul, Nat.cast_sub h] at hk
    rw [← mul_assoc, mul_comm _ (k.choose (n + 1) : ℤ), hk]
    ring
  · have hlt : k < n := not_le.mp h
    simp [Nat.choose_eq_zero_of_lt hlt,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]


theorem theta_pow_mul (q : PowerSeries ℤ) (n : ℕ) :
    theta (q ^ n) * q = (n : PowerSeries ℤ) * q ^ n * theta q := by
  cases n with
  | zero => simp
  | succ n =>
    rw [theta_pow, Nat.succ_sub_one, pow_succ]
    ring

/-- The scaled recurrence has no division, also when q is zero. -/
theorem bop_scaled_succ (q g : PowerSeries ℤ) (n : ℕ) :
    ((n + 1).factorial : PowerSeries ℤ) * q ^ (n + 1) * bop (n + 1) g =
      q * theta ((n.factorial : PowerSeries ℤ) * q ^ n * bop n g) -
        (n : PowerSeries ℤ) * (q + theta q) *
          ((n.factorial : PowerSeries ℤ) * q ^ n * bop n g) := by
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  rw [show (((n + 1 : ℕ) : PowerSeries ℤ) * n.factorial) * (q ^ n * q) * bop (n+1) g =
      n.factorial * q ^ n * q * (((n + 1 : ℕ) : PowerSeries ℤ) * bop (n+1) g) by ring,
    bop_succ]
  simp only [theta_mul, theta_natCast, zero_mul, zero_add]
  linear_combination -(n.factorial : PowerSeries ℤ) * bop n g * theta_pow_mul q n

/-- Differentiate a finite linear combination using the given first-order system. -/
theorem theta_system_sum {ι : Type*} [Fintype ι] (q : PowerSeries ℤ)
    (Y A : ι → PowerSeries ℤ) (C : ι → ι → PowerSeries ℤ)
    (hsys : ∀ i, q * theta (Y i) = ∑ j, C i j * Y j) (n : ℕ) :
    q * theta (∑ i, A i * Y i) -
        (n : PowerSeries ℤ) * (q + theta q) * (∑ i, A i * Y i) =
      ∑ i, (q * theta (A i) - n * (q + theta q) * A i +
        ∑ j, A j * C j i) * Y i := by
  have hf : (∑ i, (∑ j, A j * C j i) * Y i) = ∑ j, A j * (q * theta (Y j)) := by
    simp_rw [Finset.sum_mul, hsys, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [theta_sum]
  simp only [add_mul, Finset.sum_add_distrib, hf]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [theta_mul]
  ring

open Polynomial in
theorem bop_system_identity {r : ℕ} (hr : 0 < r) (Y : Fin r → PowerSeries ℤ)
    (Q : ℤ[X]) (C : Matrix (Fin r) (Fin r) ℤ[X])
    (hsys : ∀ i, (Q : PowerSeries ℤ) * theta (Y i) =
      ∑ j, (C i j : PowerSeries ℤ) * Y j)
    (P : ℕ → Fin r → ℤ[X])
    (h0 : ∀ i, P 0 i = if i.val = 0 then 1 else 0)
    (hstep : ∀ n i, P (n+1) i = Q * (X * derivative (P n i)) -
      (n : ℤ[X]) * (Q + X * derivative Q) * P n i + ∑ j, P n j * C j i)
    (n : ℕ) :
    (n.factorial : PowerSeries ℤ) * (Q : PowerSeries ℤ) ^ n * bop n (Y ⟨0,hr⟩) =
      ∑ i, (P n i : PowerSeries ℤ) * Y i := by
  induction n with
  | zero =>
    rw [Finset.sum_eq_single (⟨0,hr⟩ : Fin r)]
    · simp [h0]
    · intro i _ hi
      have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [h0, h]
    · simp
  | succ n ih =>
    rw [bop_scaled_succ, ih, theta_system_sum _ Y _ (fun i j => (C i j : PowerSeries ℤ)) hsys]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun u : PowerSeries ℤ => u * Y i)
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (hstep n i).symm
    simp only [map_add, map_sub, map_mul, map_natCast, map_sum] at h
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply, theta_polynomial, Polynomial.coe_mul,
      Polynomial.coe_X] using h

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.PeakDefs
-- ================================================================
section

/-! Certificates for the largest index surviving modulo a prime. -/
noncomputable section
namespace Ruzsa

def PeakAt (p m : ℕ) (u : PowerSeries ℤ) : Prop :=
  (¬ (p : ℤ) ∣ PowerSeries.coeff m u) ∧
  ∀ i > m, (p : ℤ) ∣ PowerSeries.coeff i u

def PeakTop {r : ℕ} (p : ℕ) (Y : Fin r → PowerSeries ℤ)
    (u : PowerSeries ℤ) : Prop :=
  ∃ (c : ℤ) (q : Polynomial ℤ), c ≠ 0 ∧ (¬ (p : ℤ) ∣ q.leadingCoeff) ∧
    ∃ P : Fin r → Polynomial ℤ, (∀ i, (P i).natDegree ≤ q.natDegree) ∧
      (c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
        ∑ i, (P i : PowerSeries ℤ) * Y i

def PeakBase {r : ℕ} (p : ℕ) (B : Fin r → PowerSeries ℤ)
    (u : PowerSeries ℤ) : Prop :=
  ∃ b : Polynomial ℤ, (∃ h, ¬ (p : ℤ) ∣ b.coeff h) ∧
    ∃ a : Fin r → Polynomial ℤ, (b : PowerSeries ℤ) * u =
       ∑ i, (a i : PowerSeries ℤ) * B i

def peakDiag (F : Polynomial ℚ) (u : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (F.eval (n : ℚ)).num * PowerSeries.coeff n u

@[simp] theorem coeff_peakDiag (F : Polynomial ℚ) (u : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (peakDiag F u) =
      (F.eval (n : ℚ)).num * PowerSeries.coeff n u := by
  simp [peakDiag]

def PeakIntegral (F : Polynomial ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, F.eval (n : ℚ) = (z : ℚ)

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.System
-- ================================================================
section

/-! Common integral companion systems and their leading matrices at infinity. -/
noncomputable section
namespace Ruzsa
open Polynomial

structure EulerData (r : ℕ) where
  hr : 0 < r
  Y : Fin r → PowerSeries ℤ
  Q : ℤ[X]
  C : Matrix (Fin r) (Fin r) ℤ[X]
  hQ : Q ≠ 0
  indep : RowIndep Y
  upper : ∀ i j : Fin r, i.val + 1 < r →
    C i j = if i.val + 1 = j.val then Q else 0
  sys : ∀ i, (Q : PowerSeries ℤ) * theta (Y i) = ∑ j, (C i j : PowerSeries ℤ) * Y j
  cyclic : ∀ i : Fin r, Y i = theta^[i.val] (Y ⟨0,hr⟩)

namespace EulerData
variable {r : ℕ} (S : EulerData r)
def z : Fin r := ⟨0,S.hr⟩
def g : PowerSeries ℤ := S.Y S.z
def Regular : Prop := ∀ i j, (S.C i j).natDegree ≤ S.Q.natDegree
def A : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => ((S.C i j).coeff S.Q.natDegree : ℚ) / (S.Q.leadingCoeff : ℚ)

def P : ℕ → Fin r → ℤ[X]
  | 0 => fun i => if i.val = 0 then 1 else 0
  | n+1 => fun i => S.Q * (X * derivative (P n i)) -
      (n : ℤ[X]) * (S.Q + X * derivative S.Q) * P n i + ∑ j, P n j * S.C j i

theorem P_zero (i : Fin r) : S.P 0 i = if i.val = 0 then 1 else 0 := rfl
theorem P_succ (n : ℕ) (i : Fin r) :
    S.P (n+1) i = S.Q * (X * derivative (S.P n i)) -
      (n : ℤ[X]) * (S.Q + X * derivative S.Q) * S.P n i +
      ∑ j, S.P n j * S.C j i := rfl

def raw (L j : ℕ) (i : Fin r) : ℤ[X] :=
  Polynomial.C ((L.factorial / j.factorial : ℕ) : ℤ) * S.Q ^ (L-j) * S.P j i

def Rows (L d : ℕ) (W : ℕ → Fin r → ℤ[X]) : Prop :=
  ∀ j ≤ L, ((Polynomial.C (d : ℤ) * S.Q^L : ℤ[X]) : PowerSeries ℤ) * bop j S.g =
    ∑ i, (W j i : PowerSeries ℤ) * S.Y i

/-- An integral power series against an independent family, with a prescribed
value in the fibre at infinity. The scalar c need not be a p-unit. -/
def Top (p : ℕ) (u : PowerSeries ℤ) (v : Fin r → ℚ) : Prop :=
  ∃ (c : ℤ) (q : ℤ[X]), c ≠ 0 ∧ (¬ (p : ℤ) ∣ q.leadingCoeff) ∧
    ∃ P : Fin r → ℤ[X], (∀ i, (P i).natDegree ≤ q.natDegree) ∧
       ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
          ∑ i, (P i : PowerSeries ℤ) * S.Y i) ∧
        ∀ i, ((P i).coeff q.natDegree : ℚ) = c * (q.leadingCoeff : ℚ) * v i

end EulerData
end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Dependent
-- ================================================================
section

/-!
# Existence of a scalar differential equation for a controlled series

The finite coefficient test in Controlled gives a relation between sufficiently
many translated columns. We use the minimum order of dependence to obtain an
independent initial row and a nonzero leading polynomial.
-/

noncomputable section
namespace Ruzsa
open Polynomial Finset

/-- Collect a finite family of integer coefficients as a polynomial. -/
private def assemble {R : ℕ} (c : Fin (R + 1) → ℤ) : ℤ[X] :=
  ∑ j, Polynomial.C (c j) * X ^ j.val

private theorem assemble_coeff {R : ℕ} (c : Fin (R + 1) → ℤ) (j : Fin (R + 1)) :
    (assemble c).coeff j.val = c j := by
  simp only [assemble, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right (fun he => hij (Fin.ext he.symm))
  · simp

private theorem assemble_mul {R : ℕ} (c : Fin (R + 1) → ℤ) (u : PowerSeries ℤ) :
    (assemble c : PowerSeries ℤ) * u =
        ∑ j, (c j : PowerSeries ℤ) * (PowerSeries.X ^ j.val * u) := by
  have hcast (z : ℤ) : PowerSeries.C z = (z : PowerSeries ℤ) := by
    simpa only [Int.cast_id] using (map_intCast (PowerSeries.C (R := ℤ)) z)
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [assemble, map_sum, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, hcast, Finset.sum_mul, mul_assoc]

/-- Only the rank part of Controlled is needed. -/
theorem exists_dependent_prefix (g : PowerSeries ℤ) (hc : Controlled g)
    (hshort : ∀ i : ℕ, ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g)) :
    ∃ k : ℕ, ¬RowIndep (fun i : Fin (k+1) => theta^[i.val] g) := by
  classical
  obtain ⟨K, hK⟩ := hc.1
  choose r hr using hshort
  let R := (∑ i : Fin (K+1), r i.val) + 1
  have hR : 1 ≤ R := Nat.succ_pos _
  let I := Fin (K + 1) × Fin (R + 1)
  let f : I → PowerSeries ℤ := fun i => theta^[i.1.val] g
  let l : I → ℕ := fun i => i.2.val
  have hf (i : I) : ShortJet g R (f i) := by
    apply hr i.1.val R
    exact le_trans (Finset.single_le_sum (f := fun j : Fin (K+1) => r j.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.1)) (Nat.le_succ _)
  have hl (i : I) : l i ≤ R := Nat.le_of_lt_succ i.2.isLt
  let v : I → Fin (K*R) → ℤ := fun i n =>
    PowerSeries.coeff n.val (PowerSeries.X ^ l i * f i)
  have hdep : ¬LinearIndependent ℤ v := by
    intro h
    have hcard := h.fintype_card_le_finrank
    simp only [I, Fintype.card_prod, Fintype.card_fin, Module.finrank_pi] at hcard
    nlinarith
  obtain ⟨c, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hzero := hK hR f hf l hl c (by
    intro n hn
    have ht := congrFun hsum (⟨n, hn⟩ : Fin (K * R))
    simpa only [v, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using ht)
  refine ⟨K, ?_⟩
  intro hind
  have hz : (∑ j : Fin (K + 1),
      (assemble (fun k : Fin (R+1) => c (j,k)) : PowerSeries ℤ) * theta^[j.val] g) = 0 := by
    simp_rw [assemble_mul]
    rw [Fintype.sum_prod_type] at hzero
    exact hzero
  have hj := hind (fun j => assemble (fun k : Fin (R+1) => c (j,k))) hz i.1
  have hj' := congrArg (fun p : ℤ[X] => p.coeff i.2.val) hj
  apply hi
  simpa only [assemble_coeff, Polynomial.coeff_zero] using hj'

theorem exists_equation (g : PowerSeries ℤ) (hg : g ≠ 0) (hc : Controlled g)
    (hshort : ∀ i : ℕ, ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g)) :
    ∃ r : ℕ, 0 < r ∧ RowIndep (fun i : Fin r => theta^[i.val] g) ∧
    ∃ (Q : ℤ[X]) (w : Fin r → ℤ[X]), Q ≠ 0 ∧
        (Q : PowerSeries ℤ) * theta^[r] g =
          ∑ i, (w i : PowerSeries ℤ) * theta^[i.val] g := by
  classical
  have hex := exists_dependent_prefix g hc hshort
  let r := Nat.find hex
  have hbad : ¬RowIndep (fun i : Fin (r+1) => theta^[i.val] g) := Nat.find_spec hex
  have hr : 0 < r := by
    by_contra! h
    have h0 : r = 0 := Nat.eq_zero_of_le_zero h
    rw [h0] at hbad
    apply hbad
    intro P heq i
    have hz : (P 0 : PowerSeries ℤ) * g = 0 := by simpa using heq
    have hpoly : P 0 = 0 :=
      Polynomial.coe_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hg)
    simpa only [Fin.eq_zero i] using hpoly
  have hprev : RowIndep (fun i : Fin r => theta^[i.val] g) := by
    have hmin : ¬¬RowIndep (fun i : Fin (r-1+1) => theta^[i.val] g) :=
      Nat.find_min hex (Nat.sub_lt hr Nat.one_pos)
    rw [Nat.sub_add_cancel hr] at hmin
    exact not_not.mp hmin
  unfold RowIndep at hbad
  push Not at hbad
  obtain ⟨P, hsum, i, hi⟩ := hbad
  rw [Fin.sum_univ_castSucc] at hsum
  have hlead : P (Fin.last r) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.coe_zero, zero_mul, add_zero] at hsum
    have hP := hprev (fun j => P j.castSucc) hsum
    exact hi (Fin.lastCases (motive := fun j => P j = 0) hz hP i)
  refine ⟨r, hr, hprev, -P (Fin.last r), (fun j => P j.castSucc), neg_ne_zero.mpr hlead, ?_⟩
  rw [Polynomial.coe_neg, neg_mul]
  exact (eq_neg_of_add_eq_zero_left hsum).symm


/-- Put a minimal scalar equation in integral companion form. -/
theorem system_of_controlled (g : PowerSeries ℤ) (hg : g ≠ 0) (hc : Controlled g)
    (hshort : ∀ i : ℕ, ∃ R : ℕ, ∀ L ≥ R, ShortJet g L (theta^[i] g)) :
    ∃ r : ℕ, ∃ S : EulerData r, S.g = g := by
  obtain ⟨r, hr, hind, Q, w, hQ, heq⟩ := exists_equation g hg hc hshort
  let Y : Fin r → PowerSeries ℤ := fun i => theta^[i.val] g
  let C : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of fun i j =>
    if i.val + 1 < r then (if i.val + 1 = j.val then Q else 0) else w j
  have hupper (i j : Fin r) (h : i.val + 1 < r) :
      C i j = if i.val + 1 = j.val then Q else 0 := by
    simp [C, h]
  have hsys (i : Fin r) :
      (Q : PowerSeries ℤ) * theta (Y i) = ∑ j, (C i j : PowerSeries ℤ) * Y j := by
    by_cases h : i.val + 1 < r
    · let j : Fin r := ⟨i.val + 1, h⟩
      rw [sum_eq_single j]
      · rw [hupper i j h, ite_eq_left rfl]
        simp only [Y, j, Function.iterate_succ_apply']
      · intro j' _ hj'
        have hne : i.val + 1 ≠ j'.val := fun e => hj' (Fin.ext e.symm)
        rw [hupper i j' h, ite_eq_right hne, Polynomial.coe_zero, zero_mul]
      · simp
    · have he : i.val + 1 = r := by omega
      have ht : theta (Y i) = theta^[r] g :=
        (Function.iterate_succ_apply' theta i.val g).symm.trans
          (congrArg (fun m => theta^[m] g) he)
      rw [ht, heq]
      apply Finset.sum_congr rfl
      intro j _
      have hij : C i j = w j := by simp [C, h]
      rw [hij]
  let S : EulerData r := {
    hr := hr
    Y := Y
    Q := Q
    C := C
    hQ := hQ
    indep := hind
    upper := hupper
    sys := hsys
    cyclic := fun _ => rfl
  }
  exact ⟨r, S, rfl⟩

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Bounds
-- ================================================================
section

noncomputable section
namespace Ruzsa.EulerData
open Polynomial
variable {r : ℕ} (S : EulerData r)

/-- Common denominator estimate with the regular bound on degrees. -/
def RowBound : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L →
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((C : ℝ) * L) ∧
      ∃ W : ℕ → Fin r → ℤ[X], S.Rows L d W ∧
        ∀ j ≤ L, ∀ i, (W j i).natDegree ≤ L * S.Q.natDegree

/-- A nonzero small polynomial denominator for every 0/1 sum of jets. -/
def SumBound : Prop :=
  ∃ B : ℕ, ∀ L : ℕ, 1 ≤ L →
    ∀ b : Fin (L+1) → Bool, ∃ (V : ℤ[X]) (P : Fin r → ℤ[X]),
      V ≠ 0 ∧ (V.leadingCoeff.natAbs : ℝ) ≤ Real.exp ((B : ℝ) * L) ∧
      (V : PowerSeries ℤ) * (∑ j, if b j then bop j.val S.g else 0) =
        ∑ i, (P i : PowerSeries ℤ) * S.Y i

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.Raw
-- ================================================================
section

/-!
# Integral representatives of the divided Euler derivatives

The numerator at level j has degree at most j M.  Clearing all the rows
at any fixed level L therefore requires no additional degree beyond L M.
-/

noncomputable section
namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

private theorem coeNatPoly (n : ℕ) :
    ((n : ℤ[X]) : PowerSeries ℤ) = (n : PowerSeries ℤ) :=
  map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) n

theorem P_identity (j : ℕ) :
    (j.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^j * bop j S.g =
      ∑ i, (S.P j i : PowerSeries ℤ) * S.Y i :=
  bop_system_identity S.hr S.Y S.Q S.C S.sys S.P S.P_zero S.P_succ j

/-- Rescaling to the same denominator simultaneously for all j ≤ L. -/
theorem raw_rows (L : ℕ) : S.Rows L L.factorial (S.raw L) := by
  intro j hj
  let d := L.factorial / j.factorial
  have hd : (L.factorial : PowerSeries ℤ) =
      (d : PowerSeries ℤ) * (j.factorial : PowerSeries ℤ) := by
    rw [← Nat.cast_mul, show d * j.factorial = L.factorial from
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)]
  have hp : (S.Q : PowerSeries ℤ)^L =
      (S.Q : PowerSeries ℤ)^(L-j) * (S.Q : PowerSeries ℤ)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have he : (L.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^L * bop j S.g =
      ((d : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^(L-j)) *
      ((j.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^j * bop j S.g) := by
    rw [hd,hp]
    ring
  simp only [raw, Polynomial.C_eq_natCast, Polynomial.coe_mul, coeNatPoly, Polynomial.coe_pow]
  rw [he, S.P_identity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [d]
  ring

/-- Uniqueness of every coefficient after clearing the two representations.
The power series proof does not divide by the auxiliary denominator. -/
theorem raw_single (j : ℕ) (V : ℤ[X]) (P : Fin r → ℤ[X])
    (he : (V : PowerSeries ℤ) * bop j S.g =
      ∑ i, (P i : PowerSeries ℤ) * S.Y i) :
    ∀ i, V * S.P j i = (j.factorial : ℤ[X]) * S.Q^j * P i := by
  let d : ℤ[X] := (j.factorial : ℤ[X]) * S.Q^j
  have hd : (d : PowerSeries ℤ) =
      (j.factorial : PowerSeries ℤ) * (S.Q : PowerSeries ℤ)^j := by
    simp only [d, Polynomial.coe_mul, coeNatPoly, Polynomial.coe_pow]
  have hz : (∑ i, ((V * S.P j i - d * P i : ℤ[X]) : PowerSeries ℤ) * S.Y i) = 0 := by
    have hsub (a b : ℤ[X]) :
        ((a - b : ℤ[X]) : PowerSeries ℤ) = (a : PowerSeries ℤ) - (b : PowerSeries ℤ) :=
      map_sub (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) a b
    simp only [hsub, Polynomial.coe_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [← S.P_identity, ← he, hd]
    ring
  intro i
  exact sub_eq_zero.mp
    (S.indep (fun k => V * S.P j k - d * P k) hz i)

private theorem thetaPoly_degree (p : ℤ[X]) :
    (X * derivative p).natDegree ≤ p.natDegree := by
  by_cases hp : p.natDegree = 0
  · simp [derivative_of_natDegree_zero hp]
  have h := natDegree_mul_le (p := (X : ℤ[X])) (q := derivative p)
  rw [natDegree_X] at h
  have := natDegree_derivative_lt hp
  omega

/-- Degree control is independent of the choice of the common denominator. -/
theorem P_deg (M : ℕ) (hq : S.Q.natDegree ≤ M)
    (hc : ∀ i j, (S.C i j).natDegree ≤ M) (j : ℕ) :
    ∀ i, (S.P j i).natDegree ≤ j*M := by
  induction j with
  | zero => intro i; rw [S.P_zero]; split <;> simp
  | succ j ih =>
    intro i
    rw [S.P_succ, Nat.succ_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [add_comm (j*M)]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact natDegree_mul_le_of_le hq ((thetaPoly_degree _).trans (ih i))
      · refine natDegree_mul_le_of_le ?_ (ih i)
        apply natDegree_mul_le.trans
        rw [natDegree_natCast,zero_add]
        exact (natDegree_add_le _ _).trans
          (max_le hq ((thetaPoly_degree _).trans hq))
    · exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
        natDegree_mul_le_of_le (ih k) (hc k i)

theorem raw_deg (M : ℕ) (hq : S.Q.natDegree ≤ M)
    (hc : ∀ i j, (S.C i j).natDegree ≤ M) (L : ℕ) :
    ∀ j ≤ L, ∀ i, (S.raw L j i).natDegree ≤ L*M := by
  intro j hj i
  unfold raw
  apply natDegree_mul_le.trans
  have hleft :
      (Polynomial.C ((L.factorial/j.factorial : ℕ) : ℤ) * S.Q ^ (L-j)).natDegree ≤
        (L-j)*M := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact natDegree_pow_le_of_le _ hq
  exact (Nat.add_le_add hleft (S.P_deg M hq hc j i)).trans
    (by rw [← Nat.add_mul, Nat.sub_add_cancel hj])

theorem raw_deg_regular (reg : S.Regular) (L : ℕ) :
    ∀ j ≤ L, ∀ i, (S.raw L j i).natDegree ≤ L*S.Q.natDegree :=
  S.raw_deg S.Q.natDegree le_rfl reg L

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.Content
-- ================================================================
section

namespace Ruzsa

open Polynomial

/-- A content argument clears each coefficient, including the zero polynomial case. -/
theorem coeff_dvd_of_cleared {H P R : ℤ[X]} {D : ℤ}
    (h : H * P = C D * R) (i j : ℕ) :
    D ∣ H.coeff i * P.coeff j := by
  have hd : D ∣ (H * P).content := dvd_content_iff_C_dvd.mpr ⟨R, h⟩
  rw [content_mul] at hd
  exact hd.trans (mul_dvd_mul (content_dvd_coeff i) (content_dvd_coeff j))

theorem leadingCoeff_dvd_of_cleared {H P R : ℤ[X]} {D : ℤ}
    (h : H * P = C D * R) (j : ℕ) :
    D ∣ H.leadingCoeff * P.coeff j :=
  coeff_dvd_of_cleared h H.natDegree j

end Ruzsa
end

-- ================================================================
-- Ruzsa.Siegel
-- ================================================================
section

/-!
# Small integral relations for the Ruzsa argument

The size of the selected system is measured by the rank of the rows over ℚ.
Consequently the number of original equations does not enter the height bound.
-/

namespace Ruzsa

open Matrix

section SmallKernel

attribute [local instance] Matrix.seminormedAddCommGroup

private theorem siegel_rpow_bound (m n K C : ℕ)
    (hm : m + K ≤ n) (hn : n ≤ C * K) (hK : 0 < K)
    (B : ℝ) (hB : 0 ≤ B) (hB' : B ≤ Real.exp ((C : ℝ) * K)) :
    ((n : ℝ) * B) ^ ((m : ℝ) / ((n : ℝ) - m)) ≤
      Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hm' : (m : ℝ) + K ≤ n := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ (C : ℝ) * K := by exact_mod_cast hn
  have hs : (K : ℝ) ≤ (n : ℝ) - m := by linarith
  have hd := hk.trans_le hs
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ C := by
    rw [div_le_iff₀ hd]
    exact (show (m : ℝ) ≤ C * (K : ℝ) by linarith).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
  have ha : (n : ℝ) ≤ Real.exp ((C : ℝ) * K) := by
    linarith [Real.add_one_le_exp ((C : ℝ) * K)]
  have hb : (n : ℝ) * B ≤ Real.exp ((C : ℝ) * K + (C : ℝ) * K) := by
    rw [Real.exp_add]
    exact mul_le_mul ha hB' hB (Real.exp_pos _).le
  refine (Real.rpow_le_rpow (by positivity) hb
    (div_nonneg (Nat.cast_nonneg m) hd.le)).trans ?_
  rw [← Real.exp_mul, Real.exp_le_exp]
  calc
    _ ≤ ((C : ℝ) * K + (C : ℝ) * K) * C :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by push_cast; ring

private theorem siegel_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (K C : ℕ) (hK : 0 < K)
    (hn : Fintype.card κ ≤ C * K)
    (hm : Fintype.card ι + K ≤ Fintype.card κ)
    (hsize : ∀ i j, |(A i j : ℝ)| ≤ Real.exp ((C : ℝ) * K)) :
    ∃ t : κ → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j, |(t j : ℝ)| ≤ Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  classical
  have hlt : Fintype.card ι < Fintype.card κ := by omega
  by_cases hp : 0 < Fintype.card ι
  · obtain ⟨t, ht, heq, hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hp
    have ha : max 1 ‖A‖ ≤ Real.exp ((C : ℝ) * K) := by
      refine max_le (Real.one_le_exp (by positivity)) ?_
      rw [Matrix.norm_le_iff (Real.exp_pos _).le]
      intro i j
      rw [Int.norm_eq_abs]
      exact hsize i j
    refine ⟨t, ht, heq, fun j ↦ ?_⟩
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm t j).trans
      (hb.trans (siegel_rpow_bound _ _ _ _ hm hn hK _ (by positivity) ha))
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
    · intro hz
      obtain ⟨j⟩ := ‹Nonempty κ›
      exact one_ne_zero (congrFun hz j)
    · exact funext fun i ↦ isEmptyElim i
    · intro j
      simpa using (Real.one_le_exp (show (0 : ℝ) ≤ ((2 * C * C : ℕ) : ℝ) * K by positivity))

/-- A system of integer equations with at least K dimensions of freedom
has a small nonzero integral solution. Only the number of columns is bounded. -/
theorem exists_small_int_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (K C : ℕ) (hK : 0 < K)
    (hn : Fintype.card κ ≤ C * K)
    (hrank : (A.map (fun z : ℤ => (z : ℚ))).rank + K ≤ Fintype.card κ)
    (hsize : ∀ i j, |(A i j : ℝ)| ≤ Real.exp ((C : ℝ) * K)) :
    ∃ t : κ → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j, |(t j : ℝ)| ≤ Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  classical
  let v : ι → κ → ℚ := fun i j ↦ A i j
  obtain ⟨J, f, hf, hspan, hli⟩ := exists_linearIndependent' ℚ v
  let : Finite J := Finite.of_injective f hf
  let : Fintype J := Fintype.ofFinite J
  have hcard : Fintype.card J + K ≤ Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hspan]
    rw [← Matrix.finrank_span_range_row] at hrank
    exact hrank
  let B : Matrix J κ ℤ := Matrix.of fun i j ↦ A (f i) j
  obtain ⟨t, ht, heq, hb⟩ :=
    siegel_rows B K C hK hn hcard (fun i j ↦ hsize (f i) j)
  refine ⟨t, ht, ?_, hb⟩
  have hzero : ∀ x ∈ Submodule.span ℚ (Set.range (v ∘ f)),
      ∑ k, x k * (t k : ℚ) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      have hi := congrFun heq i
      rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at hi
      change ∑ k, (B i k : ℚ) * (t k : ℚ) = 0
      exact_mod_cast hi
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  rw [hspan] at hzero
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply]
  have h := hzero (v i) (Submodule.subset_span (Set.mem_range_self i))
  change ∑ k, (A i k : ℚ) * (t k : ℚ) = 0 at h
  exact_mod_cast h

/-- Kernel-dimension formulation with a prescribed independent family of witnesses. -/
theorem exists_small_int_kernel_of_independent {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (K C : ℕ) (hK : 0 < K)
    (hn : Fintype.card κ ≤ C * K)
    (v : Fin K → κ → ℚ) (hli : LinearIndependent ℚ v)
    (hker : ∀ i, (A.map (fun z : ℤ => (z : ℚ))).mulVec (v i) = 0)
    (hsize : ∀ i j, |(A i j : ℝ)| ≤ Real.exp ((C : ℝ) * K)) :
    ∃ t : κ → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j, |(t j : ℝ)| ≤ Real.exp (((2 * C * C : ℕ) : ℝ) * K) := by
  classical
  refine exists_small_int_kernel A K C hK hn ?_ hsize
  let V : Matrix (Fin K) κ ℚ := Matrix.of v
  have hv : V.rank = K := by
    have hr : LinearIndependent ℚ V.row := hli
    simpa using hr.rank_matrix
  have hz : A.map (fun z : ℤ => (z : ℚ)) * Vᵀ = 0 := by
    ext i j
    exact congrFun (hker j) i
  simpa only [Matrix.rank_transpose, hv] using Matrix.rank_add_rank_le_card_of_mul_eq_zero hz

end SmallKernel


section CommonClearer

private theorem siegel_lcm_pow_dvd {α : Type*} (s : Finset α) (d : α → ℕ)
    (hd : ∀ i, 0 < d i) (K U : ℕ) (hu : 0 < U)
    (h : ∀ i, d i ^ K ∣ U) : (s.lcm d) ^ K ∣ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ha : d i ≠ 0 := (hd i).ne'
    have hb : s.lcm d ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ ↦ (hd j).ne')
    have hab : (d i).lcm (s.lcm d) ≠ 0 := lcm_ne_zero_iff.mpr ⟨ha, hb⟩
    have h₁ := (Nat.factorization_le_iff_dvd (pow_ne_zero K ha) hu.ne').mpr (h i)
    have h₂ := (Nat.factorization_le_iff_dvd (pow_ne_zero K hb) hu.ne').mpr ih
    rw [Finset.lcm_insert]
    change (d i).lcm (s.lcm d) ^ K ∣ U
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero K hab) hu.ne']
    intro p
    have hp := h₁ p
    have hp' := h₂ p
    simp only [Nat.factorization_pow, Nat.factorization_lcm ha hb,
      smul_apply, Finsupp.sup_apply] at hp hp' ⊢
    rcases le_total ((d i).factorization p) ((s.lcm d).factorization p) with h | h
    · rw [max_eq_right h]
      exact hp'
    · rw [max_eq_left h]
      exact hp

private def siegel_flip {ι : Type*} [DecidableEq ι] (i : ι) : Equiv.Perm (ι → Bool) where
  toFun b j := if j = i then !(b j) else b j
  invFun b j := if j = i then !(b j) else b j
  left_inv b := by funext j; by_cases h : j = i <;> simp [h]
  right_inv b := by funext j; by_cases h : j = i <;> simp [h]

private theorem siegel_min_clearer {β : Type*} (W : β → ℤ) (D : ℕ) (hD : 0 < D) :
    ∃ d : ℕ, 0 < d ∧ (∀ k, (D : ℤ) ∣ (d : ℤ) * W k) ∧
      ∀ u : ℕ, (∀ k, (D : ℤ) ∣ (u : ℤ) * W k) → d ∣ u := by
  classical
  let P : ℕ → Prop := fun d ↦ 0 < d ∧ ∀ k, (D : ℤ) ∣ (d : ℤ) * W k
  have he : ∃ d, P d := ⟨D, hD, fun _ ↦ dvd_mul_right _ _⟩
  let d := Nat.find he
  have hd : P d := Nat.find_spec he
  refine ⟨d, hd.1, hd.2, ?_⟩
  intro u hu
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hn
  refine (Nat.find_min he (Nat.mod_lt u hd.1)) ⟨Nat.pos_of_ne_zero hn, ?_⟩
  intro k
  have hc : (u : ℤ) = ↑(u % d) + (d : ℤ) * ↑(u / d) := by
    exact_mod_cast (Nat.mod_add_div u d).symm
  have hk := Int.dvd_sub (hu k) (dvd_mul_of_dvd_left (hd.2 k) (↑(u / d) : ℤ))
  convert hk using 1
  rw [hc]
  ring

/-- A single multiplier clears every coordinate. The hypothesis gives a
possibly different small multiplier for each binary sum of the rows. -/
theorem exists_common_clearer {ι β : Type*} [Fintype ι]
    (V : ι → β → ℤ) (D : ℕ) (hD : 0 < D) (B : ℝ) (hB : 1 ≤ B)
    (h : ∀ b : ι → Bool, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ∧
      ∀ k, (D : ℤ) ∣ (m : ℤ) * (∑ i, if b i then V i k else 0)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ 2 ∧
      ∀ i k, (D : ℤ) ∣ (m : ℤ) * V i k := by
  classical
  choose a ha hb hc using h
  choose d hd hclear hmin using fun i ↦ siegel_min_clearer (V i) D hD
  let L := Finset.univ.lcm d
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'
  let N := Fintype.card (ι → Bool)
  let W := ∏ b, a b
  have hW : 0 < W := Finset.prod_pos fun i _ ↦ ha i
  have hbit (i : ι) (b : ι → Bool) : d i ∣ a b * a (siegel_flip i b) := by
    apply hmin
    intro k
    let f (b : ι → Bool) := ∑ j, if b j then V j k else 0
    have hdif : f b - f (siegel_flip i b) = if b i then V i k else -V i k := by
      dsimp only [f]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · cases hbi : b i <;> simp [siegel_flip, hbi]
      · intro j _ hji
        simp [siegel_flip, hji]
      · simp
    have h₁ : (D : ℤ) ∣ ↑(a b * a (siegel_flip i b)) * f b := by
      rw [Nat.cast_mul, mul_comm, ← mul_assoc]
      exact dvd_mul_of_dvd_left (by simpa [f, mul_comm] using hc b k) _
    have h₂ : (D : ℤ) ∣ ↑(a b * a (siegel_flip i b)) * f (siegel_flip i b) := by
      rw [Nat.cast_mul, mul_assoc]
      exact dvd_mul_of_dvd_right (hc (siegel_flip i b) k) _
    have hh := Int.dvd_sub h₁ h₂
    rw [← mul_sub, hdif] at hh
    cases hbi : b i <;> simpa [hbi] using hh
  have hp (i : ι) : d i ^ N ∣ W ^ 2 := by
    have hz := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
      (fun _ : ι → Bool ↦ d i) (fun b ↦ a b * a (siegel_flip i b)) (fun b _ ↦ hbit i b)
    rw [Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
      Equiv.prod_comp (siegel_flip i) a] at hz
    simpa only [N, W, sq] using hz
  have hpow : L ^ N ∣ W ^ 2 := siegel_lcm_pow_dvd _ _ hd _ _ (by positivity) hp
  have hW' : (W : ℝ) ≤ B ^ N := by
    unfold W N
    rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ Nat.cast_nonneg (α := ℝ) (a i))
      (fun i _ ↦ hb i)
  refine ⟨L, Nat.pos_of_ne_zero hL, ?_, ?_⟩
  · have hN : N ≠ 0 := Fintype.card_ne_zero
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg L) (by positivity) hN).mp
    calc
      (L : ℝ) ^ N ≤ (W : ℝ) ^ 2 := by exact_mod_cast Nat.le_of_dvd (by positivity) hpow
      _ ≤ (B ^ N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg W) hW' 2
      _ = (B ^ 2) ^ N := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i k
    have hdL : (d i : ℤ) ∣ (L : ℤ) := by
      exact_mod_cast (show d i ∣ L from Finset.dvd_lcm (Finset.mem_univ i))
    exact (hclear i k).trans (mul_dvd_mul_right hdL _)

end CommonClearer

end Ruzsa
end

-- ================================================================
-- Ruzsa.Clear
-- ================================================================
section

/-!
# A common integer denominator for the integral rows

Compare two integral representatives of the same binary sum of jets.
Independence gives an identity of polynomials, so content controls every
coefficient. The simultaneous clearer need only be chosen once, even though
the row coordinate index is infinite.
-/

noncomputable section
namespace Ruzsa.EulerData

open Polynomial Finset

variable {r : ℕ} (S : EulerData r)

private theorem binary_raw_rows (L : ℕ) (b : Fin (L+1) → Bool) :
    ((Polynomial.C (L.factorial : ℤ) * S.Q^L : ℤ[X]) : PowerSeries ℤ) *
      (∑ j, if b j then bop j.val S.g else 0) =
    ∑ i, ((∑ j, if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) * S.Y i := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ j, ∑ i, ((if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) *
        S.Y i := by
      apply Finset.sum_congr rfl
      intro j _
      cases hb : b j
      · simp
      · simpa using (S.raw_rows L j.val (Nat.le_of_lt_succ j.isLt))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul]
      exact congrArg (fun z : PowerSeries ℤ => z * S.Y i)
        (map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) _ _).symm

/-- Coefficients of a binary sum are cleared by the leading coefficient
of its individual denominator. -/
theorem dvd_sum_raw (L : ℕ) (b : Fin (L+1) → Bool) (V : ℤ[X])
    (P : Fin r → ℤ[X])
    (he : (V : PowerSeries ℤ) * (∑ j, if b j then bop j.val S.g else 0) =
        ∑ i, (P i : PowerSeries ℤ) * S.Y i)
    (i : Fin r) (n : ℕ) :
    (L.factorial : ℤ) ∣ V.leadingCoeff *
      (∑ j, if b j then (S.raw L j.val i).coeff n else 0) := by
  let A : Fin r → ℤ[X] := fun i => ∑ j, if b j then S.raw L j.val i else 0
  let D : ℤ[X] := Polynomial.C (L.factorial : ℤ) * S.Q^L
  have hraw : (D : PowerSeries ℤ) * (∑ j, if b j then bop j.val S.g else 0) =
      ∑ i, (A i : PowerSeries ℤ) * S.Y i := S.binary_raw_rows L b
  have hz : (∑ i, ((V * A i - D * P i : ℤ[X]) : PowerSeries ℤ) * S.Y i) = 0 := by
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hraw, ← he]
    ring
  have hpoly : V * A i = Polynomial.C (L.factorial : ℤ) * (S.Q^L * P i) := by
    rw [← mul_assoc]
    exact sub_eq_zero.mp (S.indep (fun k => V * A k - D * P k) hz i)
  have hcoeff : (A i).coeff n = ∑ j, if b j then (S.raw L j.val i).coeff n else 0 := by
    unfold A
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    cases hb : b j <;> simp
  rw [← hcoeff]
  exact leadingCoeff_dvd_of_cleared hpoly n

/-- The uniform integer multiplier for all raw polynomials and all their coefficients. -/
theorem common_dvd_raw (hs : S.SumBound) :
    ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L →
      ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((C : ℝ) * L) ∧
        ∀ j ≤ L, ∀ i n, (L.factorial : ℤ) ∣ (d : ℤ) * (S.raw L j i).coeff n := by
  obtain ⟨B, hB⟩ := hs
  refine ⟨2 * B, ?_⟩
  intro L hL
  let A : Fin (L+1) → Fin r × ℕ → ℤ :=
    fun j k => (S.raw L j.val k.1).coeff k.2
  have hbnd : 1 ≤ Real.exp ((B : ℝ) * L) := Real.one_le_exp (by positivity)
  obtain ⟨d, hd, hsize, hall⟩ := exists_common_clearer A L.factorial
    L.factorial_pos (Real.exp ((B : ℝ) * L)) hbnd (by
      intro b
      obtain ⟨V, P, hV, hv, heq⟩ := hB L hL b
      refine ⟨V.leadingCoeff.natAbs, Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hV), hv, ?_⟩
      intro k
      have ht := S.dvd_sum_raw L b V P heq k.1 k.2
      rw [Int.natCast_natAbs]
      rcases le_or_gt 0 V.leadingCoeff with h | h
      · rw [abs_of_nonneg h]
        exact ht
      · rw [abs_of_neg h, neg_mul]
        exact dvd_neg.mpr ht)
  refine ⟨d, hd, ?_, ?_⟩
  · convert hsize using 1
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  · intro j hj i n
    exact hall ⟨j, Nat.lt_succ_of_le hj⟩ (i,n)

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.Reduced
-- ================================================================
section

/-!
# Removing the auxiliary factorial

Coefficientwise divisibility gives a quotient in ℤ[X]. Multiplying by
a nonzero constant leaves polynomial degrees unchanged, and the same
constant can be cancelled in the integral power series ring.
-/

noncomputable section
namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

/-- Divide the cleared raw rows by the single common factorial. -/
theorem rowBound_of_clear (h : S.Regular)
    (hc : ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ, 0 < d ∧
      (d : ℝ) ≤ Real.exp ((C : ℝ) * L) ∧
      ∀ j ≤ L, ∀ i n, (L.factorial : ℤ) ∣ (d : ℤ) * (S.raw L j i).coeff n) :
    S.RowBound := by
  obtain ⟨C, hc⟩ := hc
  refine ⟨C, ?_⟩
  intro L hL
  obtain ⟨d, hd, hb, hh⟩ := hc L hL
  have hw : ∀ (j : ℕ) (i : Fin r), ∃ W : ℤ[X], j ≤ L →
      Polynomial.C (d : ℤ) * S.raw L j i = Polynomial.C (L.factorial : ℤ) * W := by
    intro j i
    by_cases hj : j ≤ L
    · have hf : Polynomial.C (L.factorial : ℤ) ∣
          Polynomial.C (d : ℤ) * S.raw L j i := by
        rw [C_dvd_iff_dvd_coeff]
        intro n
        rw [coeff_C_mul]
        exact hh j hj i n
      obtain ⟨W,hW⟩ := hf
      exact ⟨W,fun _ => hW⟩
    · exact ⟨0,fun h' => (hj h').elim⟩
  choose W hW using hw
  refine ⟨d,hd,hb,W,?_,?_⟩
  · intro j hj
    have hf : (((Polynomial.C (L.factorial : ℤ) : ℤ[X]) : PowerSeries ℤ)) ≠ 0 := by
      simp [Nat.factorial_ne_zero]
    apply mul_left_cancel₀ hf
    calc
      _ = ((Polynomial.C (d : ℤ) : ℤ[X]) : PowerSeries ℤ) *
          (((Polynomial.C (L.factorial : ℤ) * S.Q^L : ℤ[X]) : PowerSeries ℤ) *
          bop j S.g) := by simp only [Polynomial.coe_mul]; ring
      _ = _ := by
        rw [S.raw_rows L j hj, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have he := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (hW j i hj)
        simp only [map_mul] at he
        rw [← mul_assoc, ← mul_assoc]
        exact congrArg (fun a : PowerSeries ℤ => a * S.Y i) he
  · intro j hj i
    have he := congrArg Polynomial.natDegree (hW j i hj)
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hf' : (L.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
    rw [natDegree_C_mul hd', natDegree_C_mul hf'] at he
    exact he ▸ S.raw_deg_regular h L j hj i

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.Regular
-- ================================================================
section

/-!
# The degree criterion at infinity for a fixed companion equation

A positive slope gives a nonzero row of leading coefficients whose growth is
at most exponential.  The denominator bound for the divided Euler derivatives
would then bound a factorial by an exponential.  All weights and polynomial
coefficients in the proof are integral.
-/

namespace Ruzsa

open Polynomial

namespace Regular

/-- The coefficient at a specified weight, or zero if no monomial reaches it. -/
private def edge (q u w : ℕ) (f : ℤ[X]) : ℤ :=
  if q * f.natDegree + u = w then f.leadingCoeff else 0

private def bound (q u w : ℕ) (f : ℤ[X]) : Prop :=
  f ≠ 0 → q * f.natDegree + u ≤ w

variable {q u w s t : ℕ} {f g : ℤ[X]}

@[simp] private lemma edge_zero (q u w : ℕ) : edge q u w 0 = 0 := by
  simp [edge]

@[simp] private lemma bound_zero (q u w : ℕ) : bound q u w 0 := by
  simp [bound]

private lemma edge_eq_coeff (hq : 0 < q) (hf : bound q u w f)
    {k : ℕ} (hk : q*k+u = w) : edge q u w f = f.coeff k := by
  by_cases hz : f = 0
  · simp [hz]
  have le := hf hz
  have lk : f.natDegree ≤ k := Nat.le_of_mul_le_mul_left (by omega) hq
  rcases lk.eq_or_lt with e | h
  · subst k
    simp [edge, hk]
  · have hlt := Nat.mul_lt_mul_of_pos_left h hq
    rw [coeff_eq_zero_of_natDegree_lt h]
    simp [edge, show q * f.natDegree + u ≠ w by omega]

private lemma bound_add (hf : bound q u w f) (hg : bound q u w g) :
    bound q u w (f+g) := by
  by_cases h : f = 0
  · simpa [h] using hg
  by_cases h' : g = 0
  · simpa [h'] using hf
  intro _
  have hm := Nat.mul_le_mul_left q (natDegree_add_le f g)
  rcases le_total f.natDegree g.natDegree with e | e
  · rw [max_eq_right e] at hm
    exact (Nat.add_le_add_right hm _).trans (hg h')
  · rw [max_eq_left e] at hm
    exact (Nat.add_le_add_right hm _).trans (hf h)

private lemma edge_add (hq : 0 < q) (hf : bound q u w f) (hg : bound q u w g) :
    edge q u w (f+g) = edge q u w f + edge q u w g := by
  by_cases h : ∃ k, q*k+u = w
  · obtain ⟨k, hk⟩ := h
    rw [edge_eq_coeff hq (bound_add hf hg) hk, edge_eq_coeff hq hf hk,
      edge_eq_coeff hq hg hk, coeff_add]
  · push Not at h
    simp [edge, h]

private lemma edge_mul (hf : bound q s w f) (hg : bound q u (t+s) g) :
    bound q u (w+t) (f*g) ∧
      edge q u (w+t) (f*g) = edge q s w f * edge q u (t+s) g := by
  by_cases h : f = 0
  · simp [h]
  by_cases h' : g = 0
  · simp [h']
  have a := hf h
  have b := hg h'
  constructor
  · intro _
    rw [natDegree_mul h h', Nat.mul_add]
    omega
  · unfold edge
    rw [natDegree_mul h h', Nat.mul_add, leadingCoeff_mul]
    split_ifs <;> omega

private lemma edge_sum {ι : Type*} (hq : 0 < q) (F : ι → ℤ[X])
    (hF : ∀ i, bound q u w (F i)) (S : Finset ι) :
    bound q u w (∑ i ∈ S, F i) ∧ edge q u w (∑ i ∈ S, F i) =
      ∑ i ∈ S, edge q u w (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨bound_add (hF i) ih.1, (edge_add hq (hF i) ih.1).trans (congrArg _ ih.2)⟩

private lemma deg_theta (f : ℤ[X]) : (X * derivative f).natDegree ≤ f.natDegree := by
  by_cases hz : f.natDegree = 0
  · simp [derivative_of_natDegree_zero hz]
  have h := (natDegree_mul_le (p := (X : ℤ[X])) (q := derivative f))
  rw [natDegree_X] at h
  have := natDegree_derivative_lt hz
  omega

private lemma deg_scalar (f Q : ℤ[X]) (n : ℕ) :
    (Q * (X * derivative f) - (n : ℤ[X]) * (Q + X * derivative Q) * f).natDegree ≤
      Q.natDegree + f.natDegree := by
  apply (natDegree_sub_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  · exact Nat.add_le_add_left (deg_theta f) _
  · apply Nat.add_le_add_right
    apply natDegree_mul_le.trans
    rw [natDegree_natCast, zero_add]
    exact (natDegree_add_le _ _).trans (max_le le_rfl (deg_theta Q))

private lemma edge_scalar (f Q : ℤ[X]) (n : ℕ)
    (hf : bound q u w f) (ht : q * Q.natDegree < t) :
    let g := Q * (X * derivative f) - (n : ℤ[X]) * (Q + X * derivative Q) * f
    bound q u (w+t) g ∧ edge q u (w+t) g = 0 := by
  by_cases h : f = 0
  · simp [h]
  have hm := Nat.mul_le_mul_left q (deg_scalar f Q n)
  rw [Nat.mul_add] at hm
  have := hf h
  dsimp only
  constructor
  · intro _
    omega
  · unfold edge
    exact ite_eq_right (by omega)

/-- We can take the denominator of the slope to be exactly r!. -/
private lemma choose_weight {r : ℕ} (Q : ℤ[X]) (a : Fin r → ℤ[X])
    (hbad : ∃ i, Q.natDegree < (a i).natDegree) :
    ∃ q h : ℕ, 0 < q ∧ 0 < h ∧
      (∀ i, q * (a i).natDegree + h*i.val ≤ q * Q.natDegree + h*r) ∧
      ∃ i, a i ≠ 0 ∧ q * (a i).natDegree + h*i.val = q * Q.natDegree + h*r := by
  obtain ⟨b,hb⟩ := hbad
  let q := r.factorial
  have hq : 0 < q := Nat.factorial_pos _
  let weight (i : Fin r) := (q / (r - i.val)) * ((a i).natDegree - Q.natDegree)
  have wt (i : Fin r) : weight i * (r-i.val) =
      q * (a i).natDegree - q * Q.natDegree := by
    have hd : r-i.val ∣ q := Nat.dvd_factorial (by omega) (by omega)
    unfold weight
    rw [mul_right_comm, Nat.div_mul_cancel hd, Nat.mul_sub]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ weight
    ⟨b,Finset.mem_univ _⟩
  have hw : 0 < weight j := by
    have hwb := wt b
    have hlt := Nat.mul_lt_mul_of_pos_left hb hq
    have : 0 < weight b := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hwb
      omega
    exact this.trans_le (hj b (Finset.mem_univ _))
  refine ⟨q, weight j, hq, hw, ?_, j, ?_, ?_⟩
  · intro i
    have hl := Nat.mul_le_mul_right (r-i.val) (hj i (Finset.mem_univ _))
    rw [wt i, Nat.mul_sub] at hl
    have hle := Nat.mul_le_mul_left (weight j) i.isLt.le
    omega
  · intro hz
    have hpos := Nat.mul_pos hw (show 0 < r-j.val by omega)
    rw [wt, hz, natDegree_zero, Nat.mul_zero, Nat.zero_sub] at hpos
    omega
  · have hpos := Nat.mul_pos hw (show 0 < r-j.val by omega)
    have he := wt j
    rw [Nat.mul_sub] at he hpos
    omega

private lemma factorial_exceeds (B L : ℕ) :
    ∃ n, B^(n+1)*L^n < n.factorial := by
  let a := B*(L+1)
  let m := a^2
  let n := m+(m+1)
  refine ⟨n, ?_⟩
  calc
    B^(n+1) * L^n ≤ B^(n+1) * (L+1)^(n+1) := by
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left (Nat.le_succ L) n).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    _ = a^(n+1) := (mul_pow _ _ _).symm
    _ = m^(m+1) := by
      unfold m
      rw [← pow_mul, show n + 1 = 2 * (a^2 + 1) by dsimp [n,m]; omega]
    _ < (m+1)^(m+1) := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
    _ ≤ m.factorial * (m+1)^(m+1) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n.factorial := Nat.factorial_mul_pow_le_factorial

private lemma factorial_lower {n : ℕ} {p Q V W : ℤ[X]} (hv : V ≠ 0) (hp : p ≠ 0)
    (he : V * p = (n.factorial : ℤ[X]) * Q^n * W) :
    n.factorial ≤ V.leadingCoeff.natAbs * p.leadingCoeff.natAbs := by
  apply Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hv))
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)))
  have hc := congrArg (fun f : ℤ[X] => f.leadingCoeff.natAbs) he
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul,
    ← C_eq_natCast, leadingCoeff_C, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
    Int.natAbs_natCast] at hc
  rw [hc]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- The leading transition is a companion matrix with a nonzero last row.
It need not be invertible on the whole space. -/
private lemma companion_nonzero {r : ℕ} (last : Fin r) (hlast : last.val + 1 = r)
    (M : Fin r → Fin r → ℤ) (a : ℤ) (ha : a ≠ 0)
    (hs : ∀ i j : Fin r, i ≠ last → M i j = if i.val + 1 = j.val then a else 0)
    (hb : ∃ i, M last i ≠ 0)
    (v : ℕ → Fin r → ℤ)
    (h0 : ∀ i, v 0 i = if i.val = 0 then 1 else 0)
    (hv : ∀ n i, v (n+1) i = ∑ j, v n j * M j i) :
    ∀ n, ∃ i, v n i ≠ 0 := by
  let S := Finset.univ.filter fun i => M last i ≠ 0
  obtain ⟨b,hb⟩ := hb
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S Fin.val
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  have hnj : M last j ≠ 0 := (Finset.mem_filter.mp hj).2
  have above (n : ℕ) (i : Fin r) (hi : n < i.val) : v n i = 0 := by
    induction n generalizing i with
    | zero => simp [h0, show i.val ≠ 0 by omega]
    | succ n ih =>
      rw [hv]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = last
      · subst u
        rw [ih last (by omega), zero_mul]
      rw [hs u i hu]
      split
      · rw [ih u (by omega), zero_mul]
      · rw [mul_zero]
  have below (n : ℕ) (i : Fin r) (hi : i.val < n) (hij : i.val < j.val) :
      v n i = 0 := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      rw [hv]
      apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u = last
      · subst u
        have hmi : M last i = 0 := by
          by_contra hne
          exact hij.not_ge (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
        rw [hmi,mul_zero]
      rw [hs u i hu]
      split
      · rw [ih u (by omega) (by omega), zero_mul]
      · rw [mul_zero]
  intro n
  induction n with
  | zero =>
    refine ⟨⟨0,by omega⟩,?_⟩
    simp [h0]
  | succ n ih =>
    by_cases h : v n last ≠ 0
    · have hn : last.val ≤ n := le_of_not_gt (fun e => h (above n last e))
      refine ⟨j, ?_⟩
      rw [hv, Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
      · exact mul_ne_zero h hnj
      · intro u _ hu
        rw [hs u j hu]
        split
        · rw [below n u (by omega) (by omega), zero_mul]
        · rw [mul_zero]
    · obtain ⟨i,hi⟩ := ih
      have hil : i ≠ last := by rintro rfl; contradiction
      have hlt : i.val+1 < r := by omega
      let m : Fin r := ⟨i.val+1,hlt⟩
      refine ⟨m, ?_⟩
      rw [hv, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [hs i m hil, ite_eq_left rfl]
        exact mul_ne_zero hi ha
      · intro u _ hu
        by_cases hul : u = last
        · subst u
          rw [not_ne_iff.mp h,zero_mul]
        have hx : u.val+1 ≠ m.val := fun e => hu (Fin.ext (Nat.succ.inj e))
        rw [hs u m hul, ite_eq_right hx,mul_zero]

private lemma row_growth {r : ℕ} (M : Fin r → Fin r → ℤ)
    (v : ℕ → Fin r → ℤ)
    (h0 : ∀ i, v 0 i = if i.val = 0 then 1 else 0)
    (hv : ∀ n i, v (n+1) i = ∑ j, v n j * M j i) :
    ∃ L : ℕ, ∀ n i, (v n i).natAbs ≤ L^n := by
  let L := ∑ i, ∑ j, (M j i).natAbs
  refine ⟨L, ?_⟩
  intro n i
  induction n generalizing i with
  | zero => rw [h0]; split <;> simp
  | succ n ih =>
    rw [hv, pow_succ]
    have hcol : (∑ j, (M j i).natAbs) ≤ L :=
      Finset.single_le_sum (f := fun k => ∑ j, (M j k).natAbs)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    refine (Int.natAbs_sum_le _ _).trans
      (le_trans ?_ (Nat.mul_le_mul_left (L^n) hcol))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (ih j)

private lemma step_edge {r : ℕ} (Q : ℤ[X]) (C : Matrix (Fin r) (Fin r) ℤ[X])
    (P : ℕ → Fin r → ℤ[X])
    (hstep : ∀ n i, P (n+1) i =
      Q * (X * derivative (P n i)) - (n : ℤ[X]) * (Q + X * derivative Q) * P n i +
        ∑ j, P n j * C j i)
    (h : ℕ) (hq : 0 < q) (ht : q * Q.natDegree < t)
    (hC : ∀ j i, bound q (h*i.val) (t+h*j.val) (C j i))
    (n : ℕ) (hP : ∀ i, bound q (h*i.val) (n*t) (P n i)) (i : Fin r) :
    bound q (h*i.val) ((n+1)*t) (P (n+1) i) ∧
    edge q (h*i.val) ((n+1)*t) (P (n+1) i) =
      ∑ j, edge q (h*j.val) (n*t) (P n j) * edge q (h*i.val) (t+h*j.val) (C j i) := by
  have hmul (j : Fin r) := edge_mul (hP j) (hC j i)
  have hsum := edge_sum hq (fun j => P n j * C j i) (fun j => (hmul j).1) Finset.univ
  have hlow := edge_scalar (P n i) Q n (hP i) ht
  rw [hstep, Nat.succ_mul]
  refine ⟨bound_add hlow.1 hsum.1, ?_⟩
  rw [edge_add hq hlow.1 hsum.1, hlow.2, zero_add, hsum.2]
  exact Finset.sum_congr rfl fun j _ => (hmul j).2

end Regular

open Regular in
/-- A fixed Euler companion equation with exponentially bounded leading
denominators for the divided Euler derivatives is regular at infinity. -/
theorem regular_natDegree {r : ℕ} (hr : 0 < r)
    (Q : ℤ[X]) (hQ : Q ≠ 0)
    (C : Matrix (Fin r) (Fin r) ℤ[X])
    (hC : ∀ i j : Fin r, i.val + 1 < r → C i j = if i.val + 1 = j.val then Q else 0)
    (P : ℕ → Fin r → ℤ[X])
    (h0 : ∀ i, P 0 i = if i.val = 0 then 1 else 0)
    (hstep : ∀ n i, P (n+1) i = Q * (X * derivative (P n i)) -
      (n : ℤ[X]) * (Q + X * derivative Q) * P n i + ∑ j, P n j * C j i)
    (B : ℕ) (hh : ∀ n, ∃ (V : ℤ[X]) (W : Fin r → ℤ[X]),
      V ≠ 0 ∧ V.leadingCoeff.natAbs ≤ B^(n+1) ∧
      ∀ i, V * P n i = (n.factorial : ℤ[X]) * Q^n * W i) :
    ∀ i j, (C i j).natDegree ≤ Q.natDegree := by
  let last : Fin r := ⟨r-1, by omega⟩
  have hl : last.val+1 = r := by dsimp [last]; omega
  by_contra! hbad
  have hb : ∃ i, Q.natDegree < (C last i).natDegree := by
    obtain ⟨j,i,h⟩ := hbad
    by_cases hj : j = last
    · exact ⟨i, hj ▸ h⟩
    rw [hC j i (by omega)] at h
    split at h
    · omega
    · rw [natDegree_zero] at h
      omega
  obtain ⟨q,h,hq,hhpos,hmax,hatt⟩ := choose_weight Q (C last) hb
  let t := q * Q.natDegree + h
  have ht : q * Q.natDegree < t := by unfold t; omega
  have hl' : t + h*last.val = q*Q.natDegree + h*r := by
    have he := congrArg (h * ·) hl
    rw [Nat.mul_add,Nat.mul_one] at he
    unfold t
    omega
  let M (j i : Fin r) := edge q (h*i.val) (t+h*j.val) (C j i)
  have hm : ∃ i, M last i ≠ 0 := by
    obtain ⟨i,hi,e⟩ := hatt
    refine ⟨i, ?_⟩
    unfold M edge
    rw [hl', ite_eq_left e]
    exact leadingCoeff_ne_zero.mpr hi
  have shift (j i : Fin r) (hj : j ≠ last) :
      M j i = if j.val+1=i.val then Q.leadingCoeff else 0 := by
    unfold M
    rw [hC j i (by omega)]
    split
    · rename_i e
      unfold edge
      rw [← e, Nat.mul_add,Nat.mul_one]
      exact ite_eq_left (by unfold t; omega)
    · exact edge_zero _ _ _
  have hc (j i : Fin r) : bound q (h*i.val) (t+h*j.val) (C j i) := by
    by_cases hj : j = last
    · subst j
      rw [hl']
      exact fun _ => hmax i
    rw [hC j i (by omega)]
    split
    · rename_i e
      intro _
      rw [← e, Nat.mul_add, Nat.mul_one]
      unfold t
      omega
    · exact bound_zero _ _ _
  have hp (n : ℕ) (i : Fin r) : bound q (h*i.val) (n*t) (P n i) := by
    induction n generalizing i with
    | zero =>
      rw [h0]
      split
      · rename_i e
        simp [bound,e]
      · exact bound_zero _ _ _
    | succ n ih => exact (step_edge Q C P hstep h hq ht hc n ih i).1
  let v (n : ℕ) (i : Fin r) := edge q (h*i.val) (n*t) (P n i)
  have hv0 (i : Fin r) : v 0 i = if i.val = 0 then 1 else 0 := by
    unfold v
    rw [h0]
    split
    · rename_i e
      simp [edge,e]
    · exact edge_zero _ _ _
  have hv (n : ℕ) (i : Fin r) : v (n+1) i = ∑ j, v n j * M j i :=
    (step_edge Q C P hstep h hq ht hc n (hp n) i).2
  have hnz := companion_nonzero last hl M Q.leadingCoeff
    (leadingCoeff_ne_zero.mpr hQ) shift hm v hv0 hv
  obtain ⟨L,hL⟩ := row_growth M v hv0 hv
  obtain ⟨n,hn⟩ := factorial_exceeds B L
  obtain ⟨i,hi⟩ := hnz n
  obtain ⟨V,W,hV,he,hrep⟩ := hh n
  have hlead : v n i = (P n i).leadingCoeff := by
    unfold v edge at *
    split <;> simp_all
  have hpne : P n i ≠ 0 := leadingCoeff_ne_zero.mp (hlead ▸ hi)
  have low := factorial_lower hV hpne (hrep i)
  rw [← hlead] at low
  exact hn.not_ge (low.trans (Nat.mul_le_mul he (hL n i)))

end Ruzsa
end

-- ================================================================
-- Ruzsa.RegularBound
-- ================================================================
section

/-! A single selected jet suffices for the degree bound at infinity. -/

namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

theorem regular_of_sumBound (h : S.SumBound) : S.Regular := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (B : ℝ))
  apply regular_natDegree S.hr S.Q S.hQ S.C S.upper S.P S.P_zero S.P_succ N
  intro j
  let i : Fin (j+1+1) := ⟨j, by omega⟩
  let b (k : Fin (j+1+1)) : Bool := decide (k=i)
  obtain ⟨V,P,hV,hsize,he⟩ := hB (j+1) (by omega) b
  have hone : (∑ k, if b k then bop k.val S.g else 0) = bop j S.g := by
    simp [b,i]
  rw [hone] at he
  refine ⟨V,P,hV,?_,S.raw_single j V P he⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow]
  apply hsize.trans
  rw [mul_comm, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hN.le _

end Ruzsa.EulerData
end

-- ================================================================
-- Ruzsa.SmallRelation
-- ================================================================
section

/-!
# From bounded degree to bounded coefficient height

A given polynomial relation and its shifts supply independent null vectors
for a finite system. The small integral kernel theorem bounds a second
relation. Prefix control then makes this relation exact.
-/

noncomputable section
namespace Ruzsa

open Polynomial

private def relPoly {D : ℕ} (a : Fin D → ℤ) : ℤ[X] :=
  ∑ j : Fin D, Polynomial.C (a j) * Polynomial.X ^ j.val

private theorem relPoly_coeff {D : ℕ} (a : Fin D → ℤ) (j : Fin D) :
    (relPoly a).coeff j.val = a j := by
  unfold relPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro k _ hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
    exact fun h ↦ hne (Fin.ext h.symm)

private theorem relPoly_high {D : ℕ} (a : Fin D → ℤ) (k : ℕ) (hk : D ≤ k) :
    (relPoly a).coeff k = 0 := by
  unfold relPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro j _
  exact (Polynomial.coeff_C_mul_X_pow _ _ _).trans (ite_eq_right (by omega))

private theorem relPoly_recover {D : ℕ} (p : ℤ[X]) (hp : p.natDegree < D) :
    relPoly (D := D) (fun j ↦ p.coeff j.val) = p := by
  ext k
  by_cases hk : k < D
  · exact relPoly_coeff _ ⟨k, hk⟩
  · rw [relPoly_high _ _ (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem relPoly_ps {D : ℕ} (a : Fin D → ℤ) :
    (relPoly a : PowerSeries ℤ) =
      ∑ j : Fin D, (a j : PowerSeries ℤ) * PowerSeries.X ^ j.val := by
  have hC (b : ℤ) : PowerSeries.C b = (b : PowerSeries ℤ) := by
    simpa only [Int.cast_id] using (map_intCast (PowerSeries.C (R := ℤ)) b)
  change Polynomial.coeToPowerSeries.ringHom (relPoly a) = _
  rw [relPoly, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, hC]

private theorem relPoly_relation {I : Type} [Fintype I] {D : ℕ}
    (f : I → PowerSeries ℤ) (a : I × Fin D → ℤ) :
    (∑ j : I × Fin D, (a j : PowerSeries ℤ) * (PowerSeries.X ^ j.2.val * f j.1)) =
      ∑ i, (relPoly (fun j : Fin D ↦ a (i,j)) : PowerSeries ℤ) * f i := by
  rw [Fintype.sum_prod_type]
  simp only [relPoly_ps, Finset.sum_mul, mul_assoc]

private def relShift {I : Type} (R : ℕ) (P : I → ℤ[X]) (j : Fin R)
    (k : I × Fin (2*R+1)) : ℤ :=
  (P k.1 * Polynomial.X ^ j.val).coeff k.2.val

private theorem relShift_independent {I : Type} (R : ℕ) (P : I → ℤ[X]) (i₀ : I)
    (hne : P i₀ ≠ 0) (hdeg : (P i₀).natDegree ≤ R) :
    LinearIndependent ℚ
      (fun j : Fin R ↦ fun k : I × Fin (2*R+1) ↦ (relShift R P j k : ℚ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hne'
  let s := Finset.univ.filter (fun t ↦ c t ≠ 0)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s Fin.val hs
  let k : Fin (2*R+1) := ⟨(P i₀).natDegree + m.val, by omega⟩
  have hh := congrFun hc (i₀, k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)] at hh
  · have htop : relShift R P m (i₀,k) = (P i₀).leadingCoeff := by
      exact (Polynomial.coeff_mul_X_pow (P i₀) _ _).trans Polynomial.coeff_natDegree
    rw [htop] at hh
    exact mul_ne_zero (Finset.mem_filter.mp hm).2
      (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)) hh
  · intro l _ hl
    by_cases hcl : c l = 0
    · rw [hcl, zero_mul]
    have hle := hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩)
    have hlt : l.val < m.val := lt_of_le_of_ne hle (fun h ↦ hl (Fin.ext h))
    have hz : relShift R P l (i₀,k) = 0 := by
      unfold relShift
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_mul_X_pow _ hne]
      exact Nat.add_lt_add_left hlt _
    rw [hz, Int.cast_zero, mul_zero]

private theorem relShift_zero {I : Type} [Fintype I] (R : ℕ) (P : I → ℤ[X])
    (hdeg : ∀ i, (P i).natDegree ≤ R) (f : I → PowerSeries ℤ)
    (hrel : ∑ i, (P i : PowerSeries ℤ) * f i = 0) (j : Fin R) :
    (∑ k : I × Fin (2*R+1), (relShift R P j k : PowerSeries ℤ) *
      (PowerSeries.X ^ k.2.val * f k.1)) = 0 := by
  rw [relPoly_relation]
  have hrec (i : I) :
      relPoly (fun k : Fin (2*R+1) ↦ relShift R P j (i,k)) = P i * Polynomial.X ^ j.val := by
    have hd : (P i * Polynomial.X ^ j.val).natDegree < 2*R+1 := by
      apply lt_of_le_of_lt (Polynomial.natDegree_mul_le (p := P i)
        (q := Polynomial.X ^ j.val))
      rw [Polynomial.natDegree_X_pow]
      have := hdeg i
      omega
    exact relPoly_recover (P i * Polynomial.X ^ j.val) hd
  calc
    _ = PowerSeries.X ^ j.val * ∑ i, (P i : PowerSeries ℤ) * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hrec, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    _ = 0 := by rw [hrel, mul_zero]


private theorem relJet_double {g u : PowerSeries ℤ} {R : ℕ} (h : ShortJet g R u) :
    ShortJet g (2*R) u := by
  obtain ⟨d, hd, c, hc, he⟩ := h
  exact ⟨d, by omega, c, fun i ↦ (hc i).trans (by omega), he⟩

/-- Replace an arbitrary nonzero polynomial relation on a fixed list of short jets
by one whose coefficients are all exponentially bounded in the degree cutoff. -/
theorem small_relation_on_jets (g : PowerSeries ℤ) (hc : Controlled g)
    (I : Type) [Fintype I] :
    ∃ B : ℕ, ∀ R : ℕ, 1 ≤ R → ∀ f : I → PowerSeries ℤ, (∀ i, ShortJet g R (f i)) →
    ∀ (P : I → ℤ[X]) (i₀ : I), P i₀ ≠ 0 → (∀ i, (P i).natDegree ≤ R) →
    (∑ i, (P i : PowerSeries ℤ) * f i) = 0 →
    ∃ Q : I → ℤ[X], (∃ i, Q i ≠ 0) ∧
      (∀ i k, |((Q i).coeff k : ℝ)| ≤ Real.exp ((B : ℝ) * R)) ∧
      (∑ i, (Q i : PowerSeries ℤ) * f i) = 0 := by
  classical
  obtain ⟨⟨K, hctrl⟩, hbound⟩ := hc
  obtain ⟨M, hM⟩ := hbound K
  let C := 3 * Fintype.card I + 2 * M
  refine ⟨2*C*C, ?_⟩
  intro R hR f hf P i₀ hne hdeg hrel
  let J := I × Fin (2*R+1)
  let U : J → PowerSeries ℤ := fun j ↦ f j.1
  let d : J → ℕ := fun j ↦ j.2.val
  let A : Matrix (Fin (K*(2*R))) J ℤ :=
    Matrix.of fun n j ↦ PowerSeries.coeff n.val (PowerSeries.X ^ d j * U j)
  have hR' : 1 ≤ 2*R := by omega
  have hU (j : J) : ShortJet g (2*R) (U j) := relJet_double (hf j.1)
  have hd (j : J) : d j ≤ 2*R := Nat.le_of_lt_succ j.2.isLt
  have hcard : Fintype.card J ≤ C * R := by
    simp only [J, Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ Fintype.card I * (3*R) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * Fintype.card I * R := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C; omega)
  have hA (n : Fin (K*(2*R))) (j : J) :
      |(A n j : ℝ)| ≤ Real.exp ((C : ℝ) * R) := by
    refine (hM hR' (U j) (hU j) (d j) (hd j) n.val n.isLt).trans (Real.exp_le_exp.mpr ?_)
    have hz : M * (2*R) ≤ C * R := by
      rw [← Nat.mul_assoc, Nat.mul_comm M 2]
      exact Nat.mul_le_mul_right _ (by unfold C; omega)
    exact_mod_cast hz
  have hker (l : Fin R) :
      (A.map (fun z : ℤ => (z : ℚ))).mulVec (fun j : J ↦ (relShift R P l j : ℚ)) = 0 := by
    funext n
    rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply]
    have he := congrArg (PowerSeries.coeff n.val) (relShift_zero R P hdeg f hrel l)
    simp only [map_sum, PowerSeries.coeff_intCast_mul, Int.cast_id, map_zero] at he
    have he' : ∑ j : J, A n j * relShift R P l j = 0 := by
      simpa only [A, Matrix.of_apply, J, d, U, mul_comm] using he
    change ∑ j : J, (A n j : ℚ) * (relShift R P l j : ℚ) = 0
    exact_mod_cast he'
  obtain ⟨t, ht, hzero, hsize⟩ := exists_small_int_kernel_of_independent A R C hR hcard _
    (relShift_independent R P i₀ hne (hdeg i₀)) hker hA
  refine ⟨fun i ↦ relPoly (fun j : Fin (2*R+1) ↦ t (i,j)), ?_, ?_, ?_⟩
  · by_contra! hall
    apply ht
    funext ⟨i,j⟩
    have he := congrArg (fun p : ℤ[X] ↦ p.coeff j.val) (hall i)
    change t (i,j) = 0
    simpa only [relPoly_coeff, Polynomial.coeff_zero] using he
  · intro i k
    by_cases hk : k < 2*R+1
    · rw [show k = (⟨k,hk⟩ : Fin (2*R+1)).val from rfl,
        relPoly_coeff _ (⟨k,hk⟩ : Fin (2*R+1))]
      exact hsize (i, ⟨k,hk⟩)
    · rw [relPoly_high _ k (by omega), Int.cast_zero, abs_zero]
      exact (Real.exp_pos _).le
  · rw [← relPoly_relation f t]
    apply hctrl hR' U hU d hd t
    intro n hn
    have he := congrFun hzero ⟨n,hn⟩
    rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at he
    simpa only [A, Matrix.of_apply, mul_comm] using he


/-- A small denominator for a short jet in a fixed independent list.
The unbounded input relation serves only as a degree certificate. -/
theorem small_relation {r : ℕ} (g : PowerSeries ℤ) (hc : Controlled g)
    (Y : Fin r → PowerSeries ℤ) (hi : RowIndep Y) :
    ∃ B : ℕ, ∀ R : ℕ, 1 ≤ R → (∀ i, ShortJet g R (Y i)) →
      ∀ u, ShortJet g R u →
      ∀ (H : ℤ[X]) (W : Fin r → ℤ[X]), H ≠ 0 → H.natDegree ≤ R →
      (∀ i, (W i).natDegree ≤ R) →
      (H : PowerSeries ℤ)*u = ∑ i, (W i : PowerSeries ℤ)*Y i →
      ∃ (V : ℤ[X]) (P : Fin r → ℤ[X]), V ≠ 0 ∧
        (V.leadingCoeff.natAbs : ℝ) ≤ Real.exp ((B : ℝ) * R) ∧
        (V : PowerSeries ℤ)*u = ∑ i, (P i : PowerSeries ℤ)*Y i := by
  classical
  obtain ⟨B, hB⟩ := small_relation_on_jets g hc (Option (Fin r))
  refine ⟨B, ?_⟩
  intro R hR hY u hu H W hne hdeg hW hrel
  let f : Option (Fin r) → PowerSeries ℤ := fun o ↦ o.elim u Y
  let A : Option (Fin r) → ℤ[X] := fun o ↦ o.elim H (fun i ↦ -W i)
  have hf (o) : ShortJet g R (f o) := by
    cases o with
    | none => exact hu
    | some i => exact hY i
  have hA (o) : (A o).natDegree ≤ R := by
    cases o with
    | none => exact hdeg
    | some i => simpa [A] using hW i
  have he : (∑ i, (A i : PowerSeries ℤ) * f i) = 0 := by
    rw [Fintype.sum_option]
    change (H : PowerSeries ℤ)*u + (∑ i, ((-W i : ℤ[X]) : PowerSeries ℤ)*Y i) = 0
    simp only [Polynomial.coe_neg, neg_mul, Finset.sum_neg_distrib, hrel, add_neg_cancel]
  obtain ⟨Q, hQ, hb, hz⟩ := hB R hR f hf A none hne hA he
  rw [Fintype.sum_option] at hz
  change (Q none : PowerSeries ℤ)*u + (∑ i, (Q (some i) : PowerSeries ℤ)*Y i) = 0 at hz
  refine ⟨Q none, fun i ↦ -Q (some i), ?_, ?_, ?_⟩
  · intro hzero
    have hsum : (∑ i, (Q (some i) : PowerSeries ℤ)*Y i) = 0 := by simpa [hzero] using hz
    obtain ⟨o, ho⟩ := hQ
    cases o with
    | none => exact ho hzero
    | some i => exact ho (hi (fun j ↦ Q (some j)) hsum i)
  · rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    exact hb none (Q none).natDegree
  · simp only [Polynomial.coe_neg, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hz

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Initial
-- ================================================================
section

/-!
# Initial rows of a cyclic Euler system

The first r binomial derivatives span the r ordinary Euler iterates over ℤ.
The same change of basis reads back the common polynomial denominator.
-/

noncomputable section

namespace Ruzsa.EulerData

open Polynomial Finset

variable {r : ℕ} (S : EulerData r)

/-- A single bound works for every member of the fixed companion system. -/
theorem uniform_short : ∃ B : ℕ, ∀ R ≥ B, ∀ i, ShortJet S.g R (S.Y i) := by
  choose N hN using fun i : Fin r => theta_short S.g i.val
  refine ⟨∑ i, N i, ?_⟩
  intro R hR i
  rw [S.cyclic i]
  exact hN i R ((single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hR)

private theorem initial_expansion (i : Fin r) :
    ∃ b : Fin r → ℤ, S.Y i = ∑ j, (b j : PowerSeries ℤ) * bop j.val S.g := by
  obtain ⟨b, hb⟩ := exists_newton_int ((X : ℚ[X]) ^ i.val) (r-1)
    (by rw [natDegree_X_pow]; omega) (fun n => ⟨(n : ℤ)^i.val, by simp⟩)
  rw [Nat.sub_add_cancel S.hr] at hb
  have he (n : ℕ) : (n : ℤ)^i.val = ∑ j : Fin r, b j.val * (n.choose j.val : ℤ) := by
    have h := congrArg (Polynomial.eval (n : ℚ)) hb
    rw [Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range] at h
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, binomPoly_eval_nat] at h
    exact_mod_cast h
  have hθ (k n : ℕ) :
      PowerSeries.coeff n (theta^[k] S.g) = (n : ℤ)^k * PowerSeries.coeff n S.g := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', coeff_theta, ih, pow_succ', mul_assoc]
  refine ⟨fun j => b j.val, ?_⟩
  rw [S.cyclic i]
  change theta^[i.val] S.g = _
  ext n
  rw [hθ, he, sum_mul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_intCast_mul, Int.cast_id, coeff_bop, mul_assoc]

/-- The common denominator times a standard row lies in the integer
polynomial span of the first r numerator rows. -/
theorem rows_initial {L d : ℕ} {W : ℕ → Fin r → ℤ[X]}
    (hrows : S.Rows L d W) (hr : r ≤ L) :
    ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then Polynomial.C (d : ℤ) * S.Q ^ L else 0) =
        ∑ j : Fin r, c j * W j.val l := by
  classical
  intro i
  obtain ⟨b,hb⟩ := S.initial_expansion i
  let c : Fin r → ℤ[X] := fun j => Polynomial.C (b j)
  let D : ℤ[X] := Polynomial.C (d : ℤ) * S.Q ^ L
  have hsum : (D : PowerSeries ℤ) * S.Y i =
      ∑ l, ((∑ j : Fin r, c j * W j.val l : ℤ[X]) : PowerSeries ℤ) * S.Y l := by
    rw [hb, mul_sum]
    have hcast (l : Fin r) :
        ((∑ j : Fin r, c j * W j.val l : ℤ[X]) : PowerSeries ℤ) =
          ∑ j, (b j : PowerSeries ℤ) * (W j.val l : PowerSeries ℤ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      have hc (x : ℤ) : PowerSeries.C x = (x : PowerSeries ℤ) := by
        simpa only [Int.cast_id] using map_intCast (PowerSeries.C (R := ℤ)) x
      simp only [c, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_mul, Polynomial.coe_C, hc]
    simp only [hcast, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm]
    change (b j : PowerSeries ℤ) *
        (((Polynomial.C (d : ℤ) * S.Q ^ L : ℤ[X]) : PowerSeries ℤ) * bop j.val S.g) = _
    rw [hrows j.val (j.isLt.le.trans hr), mul_sum]
    simp only [mul_assoc]
  let P : Fin r → ℤ[X] := fun l =>
    (if i = l then D else 0) - ∑ j : Fin r, c j * W j.val l
  have hP : ∀ l, P l = 0 := by
    apply S.indep
    simp only [P, Polynomial.coe_sub, sub_mul, sum_sub_distrib]
    rw [← hsum, sub_eq_zero]
    rw [sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  exact ⟨c, fun l => sub_eq_zero.mp (hP l)⟩

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.SumBound
-- ================================================================
section

/-!
# Small denominators for every binary sum of divided Euler derivatives

The raw representation has degree linear in L. It is only used as a
witness in the small-relation lemma, so its factorial coefficients cause no
loss in the final bound.
-/

noncomputable section

namespace Ruzsa.EulerData

open Polynomial

variable {r : ℕ} (S : EulerData r)

private theorem sumBound_jet {g : PowerSeries ℤ} {L R : ℕ} (hL : 1 ≤ L) (hR : L ≤ R)
    (b : Fin (L+1) → Bool) :
    ShortJet g R (∑ j, if b j then bop j.val g else 0) := by
  refine ⟨L, hR, fun j ↦ if b j then 1 else 0, ?_, ?_⟩
  · intro j
    cases hb : b j <;> simp [hb, hL.trans hR]
  · refine Finset.sum_congr rfl ?_
    intro j _
    cases hb : b j <;> simp [hb]

private theorem sumBound_raw (L : ℕ) (b : Fin (L+1) → Bool) :
    ((Polynomial.C (L.factorial : ℤ) * S.Q ^ L : ℤ[X]) : PowerSeries ℤ) *
      (∑ j, if b j then bop j.val S.g else 0) =
    ∑ i, ((∑ j, if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) * S.Y i := by
  have hcast (i : Fin r) :
      ((∑ j, if b j then S.raw L j.val i else 0 : ℤ[X]) : PowerSeries ℤ) =
      ∑ j, if b j then (S.raw L j.val i : PowerSeries ℤ) else 0 := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    cases hb : b j <;> simp
  simp only [hcast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  cases hb : b j
  · simp
  · simpa only [ite_true] using S.raw_rows L j.val (Nat.le_of_lt_succ j.isLt)

theorem sumBound_of_controlled (h : Controlled S.g) : S.SumBound := by
  classical
  obtain ⟨A, hA⟩ := S.uniform_short
  obtain ⟨B, hB⟩ := small_relation S.g h S.Y S.indep
  let M := 1 + A + S.Q.natDegree + ∑ i, ∑ j, (S.C i j).natDegree
  have hm : 1 ≤ M := by unfold M; omega
  have ham : A ≤ M := by unfold M; omega
  have hqm : S.Q.natDegree ≤ M := by unfold M; omega
  have hcm (i j) : (S.C i j).natDegree ≤ M := by
    have hi : (S.C i j).natDegree ≤ ∑ k, (S.C i k).natDegree :=
      Finset.single_le_sum (f := fun k ↦ (S.C i k).natDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    have hj : (∑ k, (S.C i k).natDegree) ≤ ∑ l, ∑ k, (S.C l k).natDegree :=
      Finset.single_le_sum (f := fun l ↦ ∑ k, (S.C l k).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact (hi.trans hj).trans (Nat.le_add_left _ _)
  refine ⟨B * M, ?_⟩
  intro L hL b
  have hLM : L ≤ L*M := Nat.le_mul_of_pos_right L hm
  have hAL : A ≤ L*M := ham.trans (Nat.le_mul_of_pos_left M hL)
  let H : ℤ[X] := Polynomial.C (L.factorial : ℤ) * S.Q ^ L
  let W : Fin r → ℤ[X] := fun i ↦ ∑ j, if b j then S.raw L j.val i else 0
  have hH : H ≠ 0 := by
    have hfact : (L.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero L
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hfact) (pow_ne_zero _ S.hQ)
  have hdeg : H.natDegree ≤ L*M := by
    unfold H
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_pow_le_of_le _ hqm
  have hW (i) : (W i).natDegree ≤ L*M := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    split
    · exact S.raw_deg M hqm hcm L j.val (Nat.le_of_lt_succ j.isLt) i
    · simp
  obtain ⟨V, P, hne, hb, hrel⟩ :=
    hB (L*M) (hL.trans hLM) (hA _ hAL) _ (sumBound_jet hL hLM b) H W hH hdeg hW
      (S.sumBound_raw L b)
  refine ⟨V, P, hne, ?_, hrel⟩
  rw [Nat.cast_mul] at hb ⊢
  convert hb using 2
  ring

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.TopTheta
-- ================================================================
section

/-!
# The Euler operator on the fibre at infinity

The leading coefficients coming from differentiating the numerator and the
denominator cancel. Only multiplication by the limiting matrix remains.
-/

noncomputable section
namespace Ruzsa.EulerData
open Polynomial Finset

private lemma top_coeff_X_deriv (P : ℤ[X]) (d : ℕ) :
    (X * derivative P).coeff d = P.coeff d * d := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private lemma top_deg_X_deriv {P : ℤ[X]} {d : ℕ} (h : P.natDegree ≤ d) :
    (X * derivative P).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [top_coeff_X_deriv, coeff_eq_zero_of_natDegree_lt (h.trans_lt hn), zero_mul]

private lemma top_coe_sum {r : ℕ} (P : Fin r → ℤ[X]) :
    ((∑ i, P i : ℤ[X]) : PowerSeries ℤ) = ∑ i, (P i : PowerSeries ℤ) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) P Finset.univ

variable {r p : ℕ} (S : EulerData r)

private def thetaNum (q : ℤ[X]) (P : Fin r → ℤ[X]) (i : Fin r) : ℤ[X] :=
  q * ((X * derivative (P i)) * S.Q + ∑ j, P j * S.C j i) -
    P i * ((X * derivative q) * S.Q)

private lemma thetaNum_data (hr : S.Regular) {q : ℤ[X]} (hn : q ≠ 0)
    {P : Fin r → ℤ[X]} (hP : ∀ i, (P i).natDegree ≤ q.natDegree) (i : Fin r) :
    (S.thetaNum q P i).natDegree ≤ (q * (q * S.Q)).natDegree ∧
      (S.thetaNum q P i).coeff (q * (q * S.Q)).natDegree =
        q.leadingCoeff * ∑ j, (P j).coeff q.natDegree * (S.C j i).coeff S.Q.natDegree := by
  have hsum : (∑ j, P j * S.C j i).natDegree ≤ q.natDegree + S.Q.natDegree := by
    apply natDegree_sum_le_of_forall_le
    exact fun j _ => natDegree_mul_le_of_le (hP j) (hr j i)
  have hdP := top_deg_X_deriv (hP i)
  have hdq := top_deg_X_deriv (P := q) le_rfl
  have hdQ : S.Q.natDegree ≤ S.Q.natDegree := le_rfl
  have hleft := natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hdP hdQ) hsum
  have hright := natDegree_mul_le_of_le hdq hdQ
  rw [natDegree_mul hn (mul_ne_zero hn S.hQ), natDegree_mul hn S.hQ]
  unfold thetaNum
  constructor
  · exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le le_rfl hleft) (natDegree_mul_le_of_le (hP i) hright))
  · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le le_rfl hleft,
      coeff_mul_add_eq_of_natDegree_le (hP i) hright, coeff_add,
      coeff_mul_add_eq_of_natDegree_le hdP hdQ, coeff_mul_add_eq_of_natDegree_le hdq hdQ,
      finsetSum_coeff, top_coeff_X_deriv, top_coeff_X_deriv, coeff_natDegree, coeff_natDegree]
    have hs : (∑ j, (P j * S.C j i).coeff (q.natDegree + S.Q.natDegree)) =
        ∑ j, (P j).coeff q.natDegree * (S.C j i).coeff S.Q.natDegree :=
      sum_congr rfl fun j _ => coeff_mul_add_eq_of_natDegree_le (hP j) (hr j i)
    rw [hs]
    ring

private lemma thetaNum_series {q : ℤ[X]} {c : ℤ} {u : PowerSeries ℤ}
    {P : Fin r → ℤ[X]}
    (h : (c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
          ∑ i, (P i : PowerSeries ℤ) * S.Y i) :
    (c : PowerSeries ℤ) * ((q * (q * S.Q) : ℤ[X]) : PowerSeries ℤ) * theta u =
      ∑ i, (S.thetaNum q P i : PowerSeries ℤ) * S.Y i := by
  have hs : (S.Q : PowerSeries ℤ) * theta (∑ i, (P i : PowerSeries ℤ) * S.Y i) =
      ∑ i, ((S.Q : PowerSeries ℤ) * theta (P i : PowerSeries ℤ) +
        ∑ j, (P j : PowerSeries ℤ) * (S.C j i : PowerSeries ℤ)) * S.Y i := by
    simpa only [Nat.cast_zero, zero_mul, sub_zero] using
      theta_system_sum S.Q S.Y (fun i => (P i : PowerSeries ℤ))
        (fun i j => (S.C i j : PowerSeries ℤ)) S.sys 0
  calc
    _ = (q : PowerSeries ℤ) * ((S.Q : PowerSeries ℤ) *
          theta ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u)) -
          (theta (q : PowerSeries ℤ) * S.Q) *
          ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u) := by
      simp only [Polynomial.coe_mul, theta_mul, theta_intCast]
      ring
    _ = _ := by
      rw [h, hs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [thetaNum, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, top_coe_sum, theta_polynomial]
      ring

theorem top_theta [Fact p.Prime] (hr : S.Regular)
    (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v) :
    S.Top p (theta u) (Matrix.vecMul v S.A) := by
  obtain ⟨c,q,hc,hq',P,hP,he,hv⟩ := hu
  have hn : q ≠ 0 := by
    rintro rfl
    exact hq' (by simp)
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  refine ⟨c, q * (q * S.Q), hc, ?_, S.thetaNum q P,
    fun i => (S.thetaNum_data hr hn hP i).1, S.thetaNum_series he, ?_⟩
  · rw [leadingCoeff_mul, leadingCoeff_mul]
    exact hp.not_dvd_mul hq' (hp.not_dvd_mul hq' hq)
  · intro i
    rw [(S.thetaNum_data hr hn hP i).2, leadingCoeff_mul, leadingCoeff_mul,
      Matrix.vecMul_apply_eq_sum]
    simp only [Int.cast_mul, Int.cast_sum, hv, A, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hQ' : (S.Q.leadingCoeff : ℚ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr S.hQ
    field_simp

/-- A vanishing value on the fibre permits multiplication by X. -/
theorem top_shift {u : PowerSeries ℤ} (h : S.Top p u 0) :
    PeakTop p S.Y (PowerSeries.X * u) := by
  obtain ⟨c,q,hc,hq,P,hP,he,hv⟩ := h
  refine ⟨c,q,hc,hq,fun i => X * P i, ?_, ?_⟩
  · intro i
    by_cases hi : P i = 0
    · simp [hi]
    have hzero : (P i).coeff q.natDegree = 0 := by
      have := hv i
      simp at this
      exact this
    have hlt : (P i).natDegree < q.natDegree := by
      refine lt_of_le_of_ne (hP i) ?_
      intro hdeg
      rw [← hdeg, coeff_natDegree] at hzero
      exact leadingCoeff_ne_zero.mpr hi hzero
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  · rw [mul_left_comm, he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coe_mul, Polynomial.coe_X, mul_assoc]

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.TopAdd
-- ================================================================
section

/-! Additivity and uniqueness for the leading value of an Euler-system row. -/

namespace Ruzsa.EulerData

open Polynomial Finset

variable {r p : ℕ} (S : EulerData r) [Fact p.Prime]

private lemma top_coeff_product (a b : ℤ[X]) {D : ℕ} (h : b.natDegree ≤ D) :
    (a*b).coeff (a.natDegree + D) = a.leadingCoeff * b.coeff D := by
  rcases h.eq_or_lt with he|hlt
  · subst D
    rw [Polynomial.coeff_mul_degree_add_degree, Polynomial.coeff_natDegree]
  · have hab : (a*b).natDegree < a.natDegree + D :=
      Polynomial.natDegree_mul_le.trans_lt (Nat.add_lt_add_left hlt _)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hab,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

private lemma top_cast_C (z : ℤ) :
    ((Polynomial.C z : ℤ[X]) : PowerSeries ℤ) = (z : PowerSeries ℤ) := by
  rw [Polynomial.coe_C]
  simp

omit [Fact p.Prime] in
theorem top_const_mul (z : ℤ) {u v} (h : S.Top p u v) :
    S.Top p ((z : PowerSeries ℤ) * u) ((z : ℚ) • v) := by
  obtain ⟨c,q,hc,hq,P,hP,hu,hv⟩ := h
  refine ⟨c,q,hc,hq,fun i => Polynomial.C z * P i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hP i),?_,?_⟩
  · rw [mul_left_comm,hu,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by
      rw [Polynomial.coe_mul,top_cast_C,mul_assoc])
  · intro i
    rw [Polynomial.coeff_C_mul,Int.cast_mul,hv,Pi.smul_apply,smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem top_remove (z : ℤ) (hz : z ≠ 0) {u v}
    (h : S.Top p ((z : PowerSeries ℤ) * u) ((z : ℚ) • v)) :
    S.Top p u v := by
  obtain ⟨c,q,hc,hq,P,hP,hu,hv⟩ := h
  refine ⟨c*z,q,mul_ne_zero hc hz,hq,P,hP,?_,?_⟩
  · rw [← hu, Int.cast_mul]
    ring
  · intro i
    rw [hv,Int.cast_mul,Pi.smul_apply,smul_eq_mul]
    ring

theorem top_add {u u' v v'} (h : S.Top p u v) (k : S.Top p u' v') :
    S.Top p (u + u') (v + v') := by
  obtain ⟨c,q,hc,hq,P,hP,hu,hv⟩ := h
  obtain ⟨d,s,hd,hs,R,hR,hu',hv'⟩ := k
  have hq0 : q ≠ 0 := by
    intro h
    exact hq (by simp [h])
  have hs0 : s ≠ 0 := by
    intro h
    exact hs (by simp [h])
  have hdeg := Polynomial.natDegree_mul hq0 hs0
  refine ⟨c*d,q*s,mul_ne_zero hc hd,?_,
    fun i => Polynomial.C d * (s * P i) + Polynomial.C c * (q * R i),?_,?_,?_⟩
  · rw [Polynomial.leadingCoeff_mul]
    exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_mul hq hs
  · intro i
    rw [hdeg]
    refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
      rw [Nat.add_comm]
      exact Nat.add_le_add_right (hP i) _
    · exact (Polynomial.natDegree_C_mul_le ..).trans
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left (hR i) _))
  · rw [Int.cast_mul,Polynomial.coe_mul]
    calc
      _ = (d : PowerSeries ℤ) * s * ((c : PowerSeries ℤ) * q * u) +
          (c : PowerSeries ℤ) * q * ((d : PowerSeries ℤ) * s * u') := by ring
      _ = _ := by
        rw [hu,hu',Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul,
            Polynomial.coe_mul,Polynomial.coe_mul,top_cast_C,top_cast_C]
        ring
  · intro i
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
      hdeg,Polynomial.leadingCoeff_mul,top_coeff_product _ _ (hR i),
      Nat.add_comm q.natDegree s.natDegree,top_coeff_product _ _ (hP i)]
    simp only [Int.cast_add, Int.cast_mul, Pi.add_apply, hv, hv']
    ring

theorem top_unique {u v w} (h : S.Top p u v) (k : S.Top p u w) : v = w := by
  have h0 : S.Top p 0 (v - w) := by
    simpa [sub_eq_add_neg] using S.top_add h (S.top_const_mul (-1) k)
  obtain ⟨c,q,hc,hq,P,-,hP,hv⟩ := h0
  rw [mul_zero] at hP
  have hvanish := S.indep P hP.symm
  have hq0 : q.leadingCoeff ≠ 0 := by
    intro hzero
    exact hq (hzero.symm ▸ dvd_zero _)
  have hn : (c:ℚ) * q.leadingCoeff ≠ 0 := by exact_mod_cast mul_ne_zero hc hq0
  apply sub_eq_zero.mp
  funext i
  exact (mul_eq_zero.mp (by simpa [hvanish] using (hv i).symm :
     (c:ℚ) * q.leadingCoeff * (v - w) i = 0)).resolve_left hn

end Ruzsa.EulerData
end

-- ================================================================
-- Ruzsa.TopAction
-- ================================================================
section

/-!
# Polynomial actions at the top degree

For an integral diagonal operator the top value changes by the same
polynomial evaluated on the leading matrix. We first clear a scalar
denominator in characteristic zero. No reduction of rational series
at a prime is involved.
-/

noncomputable section
namespace Ruzsa.EulerData
open Polynomial Matrix
variable {r p : ℕ} (S : EulerData r) [Fact p.Prime]

private theorem top_scaled (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v) (F : ℚ[X]) :
    ∃ (d : ℤ) (w : PowerSeries ℤ), d ≠ 0 ∧
      S.Top p w ((d : ℚ) • (v ᵥ* aeval S.A F)) ∧
      ∀ n : ℕ, ((PowerSeries.coeff n w : ℤ) : ℚ) =
        d * F.eval (n : ℚ) * ((PowerSeries.coeff n u : ℤ) : ℚ) := by
  induction F using Polynomial.induction_on with
  | C a =>
    refine ⟨a.den, (a.num : PowerSeries ℤ) * u, by exact_mod_cast a.den_ne_zero, ?_, ?_⟩
    · rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul,
        Matrix.vecMul_one, smul_smul, Int.cast_natCast, mul_comm (a.den : ℚ) a, Rat.mul_den_eq_num]
      exact S.top_const_mul a.num hu
    · intro n
      rw [PowerSeries.coeff_intCast_mul, Int.cast_mul, eval_C, Int.cast_natCast,
        mul_comm (a.den : ℚ) a, Rat.mul_den_eq_num]
      simp
  | add f g ihf ihg =>
    obtain ⟨a,y,ha,hy,hcy⟩ := ihf
    obtain ⟨b,z,hb,hz,hcz⟩ := ihg
    refine ⟨a*b,(b : PowerSeries ℤ)*y + (a : PowerSeries ℤ)*z,mul_ne_zero ha hb,?_,?_⟩
    · rw [map_add, Matrix.vecMul_add, smul_add, Int.cast_mul]
      have h := S.top_add (S.top_const_mul b hy) (S.top_const_mul a hz)
      simpa only [smul_smul, mul_comm (b : ℚ) (a : ℚ)] using h
    · intro n
      simp only [map_add, PowerSeries.coeff_intCast_mul, Int.cast_add, Int.cast_mul,
        Int.cast_id, hcy, hcz, eval_add]
      ring
  | monomial k a ih =>
    obtain ⟨d,w,hd,hw,he⟩ := ih
    refine ⟨d, theta w, hd, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← Matrix.vecMul_vecMul,
        ← Matrix.smul_vecMul]
      exact S.top_theta hr hq hw
    · intro n
      simp only [coeff_theta, Int.cast_mul, Int.cast_natCast, he, pow_succ,
        eval_mul, eval_X]
      ring

theorem top_peakDiag (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v)
    (F : ℚ[X]) (hF : PeakIntegral F) :
    S.Top p (peakDiag F u) (v ᵥ* aeval S.A F) := by
  obtain ⟨d,w,hd,hw,he⟩ := S.top_scaled hr hq hu F
  apply S.top_remove d hd
  have h : w = (d : PowerSeries ℤ) * peakDiag F u := by
    apply PowerSeries.ext
    intro n
    obtain ⟨c,hc⟩ := hF n
    apply Int.cast_injective (α := ℚ)
    rw [he, hc, PowerSeries.coeff_intCast_mul, coeff_peakDiag, hc, Rat.num_intCast]
    simp only [Int.cast_mul, Int.cast_id, mul_assoc]
  rw [← h]
  exact hw

theorem top_bop (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    {u : PowerSeries ℤ} {v : Fin r → ℚ} (hu : S.Top p u v) (j : ℕ) :
    S.Top p (bop j u) (v ᵥ* aeval S.A (binomPoly j)) := by
  have h : peakDiag (binomPoly j) u = bop j u := by
    ext n
    simp
  rw [← h]
  apply S.top_peakDiag hr hq hu
  intro n
  exact ⟨n.choose j, by simp⟩

theorem peakTop_action (hr : S.Regular) (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff)
    (F : ℚ[X]) (hF : PeakIntegral F) (hA : Polynomial.aeval S.A F = 0)
    (u : PowerSeries ℤ) (hu : PeakTop p S.Y u) :
    PeakTop p S.Y (PowerSeries.X * peakDiag F u) := by
  obtain ⟨c,q,hc,hqp,P,hP,he⟩ := hu
  let v : Fin r → ℚ := fun i => ((P i).coeff q.natDegree : ℚ) / (c * (q.leadingCoeff : ℚ))
  have hv : S.Top p u v := by
    refine ⟨c,q,hc,hqp,P,hP,he,?_⟩
    have hq0 : q.leadingCoeff ≠ 0 := by
      intro h
      exact hqp (h.symm ▸ dvd_zero _)
    have hn : (c : ℚ) * q.leadingCoeff ≠ 0 := by exact_mod_cast mul_ne_zero hc hq0
    intro i
    exact (mul_div_cancel₀ _ hn).symm
  apply S.top_shift
  simpa only [hA, Matrix.vecMul_zero] using S.top_peakDiag hr hq hv F hF

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.TopInitial
-- ================================================================
section

/-! Initial rows and fixed-denominator representatives for the value at infinity. -/

noncomputable section
namespace Ruzsa.EulerData
open Polynomial Finset

variable {r : ℕ} (S : EulerData r)

theorem top_first_of_ne_one (p : ℕ) (hp : p ≠ 1) :
    S.Top p S.g (Pi.single S.z 1) := by
  have h1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro h
    have hd : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h)
    exact hp (Nat.eq_one_of_dvd_one hd)
  refine ⟨1,1,one_ne_zero,by simpa using h1,
    fun i => if i = S.z then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = S.z <;> simp [hi]
  · rw [sum_eq_single S.z]
    · simp [g]
    · intro i _ hi
      simp [hi]
    · simp
  · intro i
    by_cases hi : i = S.z
    · subst i
      simp
    · simp [hi]

theorem top_first (p : ℕ) [hp : Fact p.Prime] :
    S.Top p S.g (Pi.single S.z 1) :=
  S.top_first_of_ne_one p hp.out.ne_one

theorem top_of_rows {p L d : ℕ} [hp : Fact p.Prime]
    (hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff) (hd : 0 < d)
    {W : ℕ → Fin r → ℤ[X]} (hw : S.Rows L d W)
    (hdeg : ∀ j ≤ L, ∀ i, (W j i).natDegree ≤ L * S.Q.natDegree)
    (j : ℕ) (hj : j ≤ L) :
    S.Top p (bop j S.g)
      (fun i => ((W j i).coeff (L*S.Q.natDegree) : ℚ) /
        ((d : ℚ) * (S.Q.leadingCoeff : ℚ)^L)) := by
  refine ⟨(d : ℤ),S.Q^L,by exact_mod_cast hd.ne',?_,W j,?_,?_,?_⟩
  · rw [leadingCoeff_pow]
    exact fun h => hq ((Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow h)
  · intro i
    rw [natDegree_pow]
    exact hdeg j hj i
  · have he := hw j hj
    rw [Polynomial.coe_mul, Polynomial.coe_C] at he
    simpa using he
  · intro i
    have hQ' : (S.Q.leadingCoeff : ℚ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr S.hQ
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [natDegree_pow, leadingCoeff_pow, Int.cast_pow, Int.cast_natCast]
    exact (mul_div_cancel₀ _ (mul_ne_zero hd' (pow_ne_zero L hQ'))).symm

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.VandermondeAux
-- ================================================================
section

/-!
Auxiliary bounds for the polynomial Vandermonde argument. All integrality
claims are made inside the commutative polynomial ring before evaluation.
-/

noncomputable section

open Polynomial Finset

namespace Ruzsa.Vander

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℚ

variable {r n : ℕ}

def intAt (A : Mat r) : Subring ℚ[X] :=
  Subring.comap (aeval A).toRingHom
    ((Int.castRingHom ℚ).mapMatrix (m := Fin r)).range

lemma mem_intAt_iff (A : Mat r) (P : ℚ[X]) :
    P ∈ intAt A ↔ ∀ i j, ∃ z : ℤ, aeval A P i j = (z : ℚ) := by
  rw [intAt, Subring.mem_comap, RingHom.mem_range]
  constructor
  · rintro ⟨M, h⟩ i j
    exact ⟨M i j, congrArg (fun U : Mat r => U i j) h.symm⟩
  · intro h
    choose f hf using h
    refine ⟨Matrix.of f, ?_⟩
    ext i j
    exact (hf i j).symm

lemma nat_mul_apply (A : Mat r) (d : ℕ) (P : ℚ[X]) (i j : Fin r) :
    aeval A ((d : ℚ[X]) * P) i j = (d : ℚ) * aeval A P i j := by
  rw [map_mul, map_natCast, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]

lemma det_mem_intAt (A : Mat r) (M : Matrix (Fin n) (Fin n) ℚ[X])
    (h : ∀ i j, M i j ∈ intAt A) : M.det ∈ intAt A := by
  rw [Matrix.det_apply']
  apply (intAt A).sum_mem
  intro σ _
  exact (intAt A).mul_mem (intCast_mem _ _) ((intAt A).prod_mem fun i _ => h _ _)

/-- Entrywise bounds, with no choice of a matrix norm. -/
def entryBound (A : Mat r) (P : ℚ[X]) (b : ℝ) : Prop :=
  ∀ i j, |(aeval A P i j : ℝ)| ≤ b

lemma bound_mul (A : Mat r) (P Q : ℚ[X]) {b c : ℝ} (hb : entryBound A P b)
    (hc : entryBound A Q c) : entryBound A (P*Q) ((r : ℝ)*b*c) := by
  intro i j
  rw [map_mul, Matrix.mul_apply, Rat.cast_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _k : Fin r, b*c := by
      apply sum_le_sum
      intro k _
      rw [Rat.cast_mul, abs_mul]
      exact mul_le_mul (hb i k) (hc k j) (abs_nonneg _) ((abs_nonneg _).trans (hb i k))
    _ = _ := by simp [mul_assoc]

lemma bound_one (A : Mat r) : entryBound A 1 1 := by
  intro i j
  rw [map_one, Matrix.one_apply]
  split <;> simp

lemma eq_zero_of_small (A : Mat r) (P : ℚ[X]) (hP : P ∈ intAt A)
    (hs : ∀ i j, |(aeval A P i j : ℝ)| < 1) : aeval A P = 0 := by
  ext i j
  obtain ⟨z, hz⟩ := (mem_intAt_iff A P).mp hP i j
  rw [Matrix.zero_apply, hz]
  by_contra h
  have hn : z ≠ 0 := by exact_mod_cast h
  have hlo : (1 : ℝ) ≤ |((z : ℚ) : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  exact not_lt_of_ge hlo (by simpa only [hz] using hs i j)

/-- A polynomial dividing a finite product of rational linear terms. -/
def covered (P : ℚ[X]) : Prop :=
  ∃ s : ℕ, ∃ α : Fin s → ℚ, P ∣ ∏ i, (X - C (α i))

lemma covered_one : covered 1 := ⟨0, fun _ => 0, one_dvd _⟩

lemma covered_mul {P Q : ℚ[X]} (hp : covered P) (hq : covered Q) : covered (P*Q) := by
  obtain ⟨a, u, hu⟩ := hp
  obtain ⟨b, v, hv⟩ := hq
  refine ⟨a+b, Fin.append u v, ?_⟩
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact mul_dvd_mul hu hv

lemma covered_prod {ι : Type*} (S : Finset ι) (P : ι → ℚ[X])
    (hp : ∀ i ∈ S, covered (P i)) : covered (∏ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using covered_one
  | @insert a S ha ih =>
    rw [prod_insert ha]
    exact covered_mul (hp a (mem_insert_self _ _)) (ih fun i hi => hp i (mem_insert_of_mem hi))

lemma covered_const {a : ℚ} (ha : a ≠ 0) : covered (C a) := by
  refine ⟨0, fun _ => 0, C (a⁻¹), ?_⟩
  simp [← map_mul, ha]

lemma covered_affine (a b : ℚ) (hne : b = 0 → a ≠ 0) :
    covered (C a + C b * X) := by
  by_cases h : b = 0
  · simpa [h] using covered_const (hne h)
  refine ⟨1, fun _ => -a/b, C (b⁻¹), ?_⟩
  simp only [Fin.prod_univ_one]
  have hmul : C b * C (b⁻¹) = 1 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]
  calc
    _ = X + C a * C (b⁻¹) := by simp [div_eq_mul_inv, map_mul]
    _ = (C a + C b * X) * C (b⁻¹) := by
      linear_combination -X * hmul

lemma covered_annihilator (A : Mat r) {P : ℚ[X]} (hp : covered P)
    (h : aeval A P = 0) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ, aeval A (∏ i, (X - C (α i))) = 0 := by
  obtain ⟨s, α, g, hg⟩ := hp
  exact ⟨s, α, by rw [hg, map_mul, h, zero_mul]⟩

/-- An affine grid with positive spacing in the rational direction. -/
def grid (h : ℕ) (i : Fin n) : ℚ[X] :=
  C ((i.val % h : ℕ) : ℚ) + C ((i.val / h : ℕ) : ℚ) * X

lemma covered_diff (h : ℕ) (i j : Fin n) (hij : i < j) :
    covered (grid h j - grid h i) := by
  simp only [grid]
  rw [show ∀ a b c d : ℚ[X], a+b*X-(c+d*X) = (a-c)+(b-d)*X from
    fun _ _ _ _ => by ring, ← map_sub, ← map_sub]
  apply covered_affine
  intro heq
  rw [sub_eq_zero, Nat.cast_inj] at heq
  intro heq'
  rw [sub_eq_zero, Nat.cast_inj] at heq'
  have h1 := Nat.mod_add_div j.val h
  rw [heq, heq', Nat.mod_add_div] at h1
  exact (ne_of_lt hij) (Fin.ext h1)

lemma grid_apply (A : Mat r) (h : ℕ) (i : Fin n) (a b : Fin r) :
    aeval A (grid h i) a b =
       (if a = b then ((i.val % h : ℕ) : ℚ) else 0) +
       (i.val / h : ℕ) * A a b := by
  rw [grid, C_eq_natCast, C_eq_natCast, map_add, Matrix.add_apply,
    nat_mul_apply, aeval_X, aeval_natCast, Matrix.natCast_apply]
  split <;> simp

lemma bound_grid (A : Mat r) {B : ℝ} (hB : ∀ i j, |(A i j : ℝ)| ≤ B)
    {h R : ℕ} (hh : 0 < h) (hR : (R : ℝ)*B ≤ h) (i : Fin (R*h)) :
    entryBound A (grid h i) (2*h) := by
  intro a b
  rw [grid_apply, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  refine (abs_add_le ..).trans ?_
  have hl : |((if a = b then ((i.val % h : ℕ) : ℚ) else 0 : ℚ) : ℝ)| ≤ h := by
    split
    · rw [Rat.cast_natCast, abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.mod_lt i.val hh).le
    · simp
  have hd : ((i.val / h : ℕ) : ℝ) ≤ R := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hh).mpr i.isLt).le
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (i.val / h : ℕ))]
  have hu := (mul_le_mul hd (hB a b) (abs_nonneg _) (Nat.cast_nonneg R)).trans hR
  linarith

lemma bound_prod (A : Mat r) {ι : Type*} (s : Finset ι) (P : ι → ℚ[X])
    {c : ℝ} (hp : ∀ i ∈ s, entryBound A (P i) c) :
    entryBound A (∏ i ∈ s, P i) (((r:ℝ)*c)^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_one A
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact bound_mul _ _ _ (hp a (mem_insert_self _ _))
      (ih fun i hi => hp i (mem_insert_of_mem hi))

def pairs (n : ℕ) : Finset (Σ _ : Fin n, Fin n) :=
  (univ : Finset (Fin n)).sigma fun i => Ioi i

lemma twice_card_pairs (n : ℕ) : (pairs n).card * 2 = n * (n-1) := by
  rw [pairs, card_sigma]
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n-1-i), sum_range_reflect (fun i => i),
    sum_range_id_mul_two]

lemma vandermonde_pairs (v : Fin n → ℚ[X]) :
    (Matrix.vandermonde v).det = ∏ a ∈ pairs n, (v a.2 - v a.1) := by
  rw [Matrix.det_vandermonde, pairs, prod_sigma]

lemma covered_vandermonde (h n : ℕ) :
    covered (Matrix.vandermonde (grid h : Fin n → ℚ[X])).det := by
  rw [vandermonde_pairs]
  apply covered_prod
  intro a ha
  exact covered_diff h _ _ (mem_Ioi.mp (mem_sigma.mp ha).2)

lemma bound_vandermonde (A : Mat r) {B : ℝ} (hB : ∀ i j, |(A i j : ℝ)| ≤ B)
    {h R : ℕ} (hh : 0 < h) (hR : (R : ℝ)*B ≤ h) :
    entryBound A (Matrix.vandermonde (grid h : Fin (R*h) → ℚ[X])).det
      (((r:ℝ)*(4*h))^(pairs (R*h)).card) := by
  rw [vandermonde_pairs]
  apply bound_prod
  intro a _ i j
  rw [map_sub, Matrix.sub_apply, Rat.cast_sub]
  refine (abs_sub ..).trans ?_
  linarith [bound_grid A hB hh hR a.1 i j, bound_grid A hB hh hR a.2 i j]

end Ruzsa.Vander
end
end

-- ================================================================
-- Ruzsa.Vandermonde
-- ================================================================
section

/-!
# Rational annihilators from simultaneous binomial denominators

The determinant is formed over ℚ[X]. Its value at a rational matrix is
an integral matrix whose entries have absolute value less than one.
This gives an annihilator splitting into linear factors over ℚ.
-/

noncomputable section
open Polynomial Finset

namespace Ruzsa
namespace Vander

variable {r n : ℕ}

def facProd (n : ℕ) := ∏ j ∈ range n, j.factorial

lemma pow_le_fac (n : ℕ) : ((n : ℝ) / 3)^n ≤ n.factorial := by
  have h : Real.exp (n : ℝ) ≤ 3^n := by
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    simpa only [← Real.exp_natCast_mul, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos _).le he n
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn := (Real.pow_div_factorial_le_exp n (by positivity) n).trans h
  rw [div_pow, div_le_iff₀ (by positivity : (0:ℝ) < 3^n), mul_comm]
  exact (div_le_iff₀ hf).mp hn

lemma fac_pair (n j : ℕ) (hn : 2 ≤ n) (hj : j < n) :
    ((n : ℝ) / 12)^(n-1) ≤ (j.factorial : ℝ) * (n-1-j).factorial := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : (n : ℝ)/12 ≤ ((n-1 : ℕ):ℝ)/3/2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith
  refine (pow_le_pow_left₀ (by positivity) hp (n-1)).trans ?_
  rw [div_pow, div_le_iff₀ (by positivity : (0:ℝ) < 2^(n-1))]
  apply (pow_le_fac (n-1)).trans
  have hnat : (n-1).factorial ≤ j.factorial * (n-1-j).factorial * 2^(n-1) := by
    calc
      _ = (n-1).choose j * j.factorial * (n-1-j).factorial :=
        (Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n-1)).symm
      _ = j.factorial * (n-1-j).factorial * (n-1).choose j := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  exact_mod_cast hnat

lemma facProd_lower (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ)/12)^(pairs n).card ≤ (facProd n : ℝ) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, twice_card_pairs, Nat.mul_comm n, pow_mul, pow_two, facProd, Nat.cast_prod]
  have h := Finset.prod_le_prod₀ (s := range n)
    (f := fun _ => ((n : ℝ)/12)^(n-1))
    (g := fun j => (j.factorial : ℝ) * (n-1-j).factorial)
    (fun _ _ => by positivity) (fun j hj => fac_pair n j hn (mem_range.mp hj))
  rw [prod_const, card_range, prod_mul_distrib, prod_range_reflect (fun j => (j.factorial : ℝ))]
    at h
  exact h

lemma scaled_comp (A : Mat r) (D h : ℕ)
    (hd : ∀ j : ℕ, j ≤ n → ∀ i k, ∃ z : ℤ,
       (D : ℚ) * aeval A (binomPoly j) i k = z) (a b : Fin n) :
    (D : ℚ[X]) * (binomPoly b.val).comp (grid h a) ∈ intAt A := by
  obtain ⟨c, hc⟩ := binomPoly_affine_newton (a.val % h) (a.val / h) b.val
  rw [grid, hc, Finset.mul_sum]
  apply (intAt A).sum_mem
  intro i hi
  rw [mul_left_comm, C_eq_intCast]
  apply (intAt A).mul_mem (intCast_mem _ _)
  rw [mem_intAt_iff]
  intro j k
  rw [nat_mul_apply]
  exact hd i (by have := mem_range.mp hi; omega) j k

def binomEval (v : Fin n → ℚ[X]) : Matrix (Fin n) (Fin n) ℚ[X] :=
  Matrix.of fun i j => (binomPoly j.val).comp (v i)

lemma vander_identity (v : Fin n → ℚ[X]) :
    (Matrix.vandermonde v).det = (facProd n : ℚ[X]) * (binomEval v).det := by
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun j => descPochhammer ℚ[X] j.val)
    (fun j => descPochhammer_natDegree _ _) (fun j => monic_descPochhammer _ _)]
  have hm (i j : Fin n) :
      (descPochhammer ℚ[X] j.val).eval (v i) =
        (j.val.factorial : ℚ[X]) * (binomPoly j.val).comp (v i) := by
    have hc := congrArg (fun p : ℚ[X] => p.comp (v i)) (factorial_mul_binomPoly j.val)
    rw [descPochhammer_eval_eq_prod_range]
    simpa only [Polynomial.mul_comp, Polynomial.prod_comp, sub_comp, X_comp, natCast_comp] using hc.symm
  rw [show (Matrix.of (fun i j : Fin n => (descPochhammer ℚ[X] j.val).eval (v i))) =
       (Matrix.of fun i j : Fin n => (j.val.factorial : ℚ[X]) * binomEval v i j)
       from Matrix.ext fun i j => hm i j, Matrix.det_mul_row]
  rw [facProd, ← Fin.prod_univ_eq_prod_range, Nat.cast_prod]

lemma scaled_integral (A : Mat r) (D h : ℕ)
    (hd : ∀ j : ℕ, j ≤ n → ∀ i k, ∃ z : ℤ,
       (D : ℚ) * aeval A (binomPoly j) i k = z) :
    (((D^n : ℕ) : ℚ[X]) * (binomEval (grid h : Fin n → ℚ[X])).det) ∈ intAt A := by
  have hdet := Matrix.det_smul (binomEval (grid h : Fin n → ℚ[X])) (D : ℚ[X])
  rw [Fintype.card_fin, ← Nat.cast_pow] at hdet
  rw [← hdet]
  exact det_mem_intAt _ _ (fun i j => scaled_comp A D h hd i j)

/-- The determinant upper bound is smaller than the factorial scale once
the number R of slopes is fixed sufficiently large. -/
lemma strict_bound (C : ℝ) (D R h n : ℕ) (hr : ℕ)
    (hR : 48 * (max 1 (Real.exp C))^4 * hr < (R : ℝ))
    (hh : 0 < h) (hn : 2 ≤ n) (heq : n = R*h)
    (hD : (D : ℝ) ≤ Real.exp (C * n)) :
    (D:ℝ)^n * ((hr:ℝ)*(4*h))^(pairs n).card < (facProd n : ℝ) := by
  let K := max 1 (Real.exp C)
  have hk : 1 ≤ K := le_max_left _ _
  have hk0 : 0 ≤ K := le_trans zero_le_one hk
  have hdk : (D:ℝ) ≤ K^n := by
    rw [mul_comm, Real.exp_natCast_mul] at hD
    exact hD.trans (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n)
  have hcard : n*n ≤ 4*(pairs n).card := by
    have aux := Nat.mul_le_mul_left n (show n ≤ (n-1)*2 by omega)
    rw [← Nat.mul_assoc, ← twice_card_pairs] at aux
    omega
  have hcard0 : (pairs n).card ≠ 0 := by
    have : 0 < n*n := by positivity
    omega
  have hbase : K^4*((hr:ℝ)*(4*h)) < (n:ℝ)/12 := by
    rw [heq, Nat.cast_mul]
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    change 48 * K^4 * hr < (R:ℝ) at hR
    linarith [mul_lt_mul_of_pos_right hR hh']
  have hpow : (D:ℝ)^n ≤ (K^4)^(pairs n).card := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hdk n).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hk hcard
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (by positivity)) ?_
  rw [← mul_pow]
  exact (pow_lt_pow_left₀ hbase (by positivity) hcard0).trans_le (facProd_lower n hn)

lemma force_zero (A : Mat r) {D h R : ℕ} (hh : 0 < h)
    {B : ℝ} (hb : ∀ i j, |(A i j : ℝ)| ≤ B) (hr : (R : ℝ)*B ≤ h)
    (hsmall : (D:ℝ)^(R*h) * ((r:ℝ)*(4*h))^(pairs (R*h)).card < (facProd (R*h) : ℝ))
    (hD : ∀ j : ℕ, j ≤ R*h → ∀ i k, ∃ z : ℤ,
        (D : ℚ) * aeval A (binomPoly j) i k = z) :
    aeval A (((D^(R*h) : ℕ) : ℚ[X]) *
      (Matrix.vandermonde (grid h : Fin (R*h) → ℚ[X])).det) = 0 := by
  let n := R*h
  let v := (grid h : Fin n → ℚ[X])
  let P := ((D^n : ℕ) : ℚ[X]) * (binomEval v).det
  have hid : ((D^n : ℕ) : ℚ[X]) * (Matrix.vandermonde v).det =
      (facProd n : ℚ[X]) * P := by
    rw [vander_identity, mul_left_comm]
  change aeval A (((D^n : ℕ) : ℚ[X]) * (Matrix.vandermonde v).det) = 0
  rw [hid, map_mul]
  suffices he : aeval A P = 0 by rw [he, mul_zero]
  apply eq_zero_of_small _ _ (scaled_integral A D h hD)
  intro i j
  have hentry := congrArg (fun p : ℚ[X] => |(aeval A p i j : ℝ)|) hid
  simp only [nat_mul_apply, Rat.cast_mul, Rat.cast_natCast, abs_mul, Nat.abs_cast] at hentry
  rw [Nat.cast_pow] at hentry
  have hbound := bound_vandermonde A hb hh hr i j
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (facProd n) : (0:ℝ) ≤ _)
  rw [mul_one, ← hentry]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound
    (pow_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ _) n)) hsmall

end Vander

open Vander in
/-- An exponential common denominator for the divided binomial powers of a
fixed matrix gives a rational linear-factor annihilator. -/
theorem matrix_vandermonde_annihilator {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (C : ℝ)
    (h : ∀ L : ℕ, 1 ≤ L → ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp (C * L) ∧
      ∀ j : ℕ, j ≤ L → ∀ i k, ∃ z : ℤ,
        (D : ℚ) * (Polynomial.aeval A (binomPoly j)) i k = z) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ,
      Polynomial.aeval A (∏ i, (Polynomial.X - Polynomial.C (α i))) = 0 := by
  obtain ⟨B, hb⟩ := (Set.finite_range fun p : Fin r × Fin r => |(A p.1 p.2 : ℝ)|).bddAbove
  have hB (i j : Fin r) : |(A i j : ℝ)| ≤ B := hb ⟨(i,j), rfl⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (max (2:ℝ) (48 * (max 1 (Real.exp C))^4 * r))
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 ((R:ℝ)*B))
  have hR' : 2 ≤ R := by exact_mod_cast ((le_max_left _ _).trans hR.le)
  have hm' : 0 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have hN : 2 ≤ R*m := by simpa using Nat.mul_le_mul hR' (show 1 ≤ m from hm')
  obtain ⟨D, hD, hsize, hints⟩ := h (R*m) (by omega)
  have hs := strict_bound C D R m (R*m) r
    (lt_of_le_of_lt (le_max_right _ _) hR) hm' hN rfl hsize
  have hz := force_zero A hm' hB ((le_max_right _ _).trans hm.le) hs hints
  have hd : covered ((D^(R*m) : ℕ) : ℚ[X]) := by
    rw [← Polynomial.C_eq_natCast]
    apply covered_const
    positivity
  exact covered_annihilator A (covered_mul hd (covered_vandermonde m (R*m))) hz

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Cyclic
-- ================================================================
section

/-!
# Common denominators from the first row of a companion matrix

No integrality is required of the last row, nor do we introduce factorials
in passing from the cyclic row to the other rows.
-/

open Polynomial Finset

namespace Ruzsa

/-- Left multiplication by the first i transitions reads off row i. -/
theorem cyclic_pow_mul_entry {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (z : Fin r) (hz : z.val = 0)
    (upper : ∀ i j : Fin r, i.val + 1 < r →
      A i j = if i.val + 1 = j.val then 1 else 0)
    (n : ℕ) (hn : n < r) (B : Matrix (Fin r) (Fin r) ℚ) (j : Fin r) :
    (A ^ n * B) z j = B ⟨n,hn⟩ j := by
  induction n generalizing B with
  | zero =>
    have hs : z = ⟨0,hn⟩ := Fin.ext hz
    rw [pow_zero, one_mul, hs]
  | succ n ih =>
    have hn' := Nat.lt_of_succ_lt hn
    rw [pow_succ, Matrix.mul_assoc, ih hn', Matrix.mul_apply]
    rw [sum_eq_single (⟨n+1,hn⟩ : Fin r)]
    · rw [upper _ _ hn, ite_eq_left rfl, one_mul]
    · intro a _ ha
      have ht : ¬ n+1 = a.val := fun he => ha (Fin.ext he.symm)
      rw [upper _ _ hn, ite_eq_right ht, zero_mul]
    · simp

/-- An integer-valued polynomial of degree at most d preserves a common
denominator for one matrix entry of the binomial polynomials up to d. -/
theorem binomPoly_entry_den {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (z j : Fin r) (m d : ℕ)
    (h : ∀ k ≤ d, ∃ a : ℤ, (m : ℚ) * (aeval A (binomPoly k)) z j = (a : ℚ))
    (P : ℚ[X]) (hd : P.natDegree ≤ d)
    (hv : ∀ n : ℕ, ∃ a : ℤ, P.eval (n : ℚ) = (a : ℚ)) :
    ∃ a : ℤ, (m : ℚ) * (aeval A P) z j = (a : ℚ) := by
  obtain ⟨c, hc⟩ := exists_newton_int P d hd hv
  have h' (k : ℕ) : ∃ a : ℤ, k ≤ d → (m : ℚ) * (aeval A (binomPoly k)) z j = (a : ℚ) := by
    by_cases hk : k ≤ d
    · obtain ⟨a, ha⟩ := h k hk
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hk' => (hk hk').elim⟩
  choose a ha using h'
  refine ⟨∑ k ∈ range (d+1), c k * a k, ?_⟩
  rw [hc, map_sum, Matrix.sum_apply, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul,
    Int.cast_mul, ← ha k (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

/-- A common denominator on the first row through L+r works on the whole
matrix through L. -/
theorem cyclic_binom_den {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (z : Fin r) (hz : z.val = 0)
    (upper : ∀ i j : Fin r, i.val + 1 < r →
      A i j = if i.val + 1 = j.val then 1 else 0)
    (m L : ℕ)
    (h : ∀ k ≤ L+r, ∀ j : Fin r, ∃ a : ℤ,
      (m : ℚ) * (aeval A (binomPoly k)) z j = (a : ℚ)) :
    ∀ k ≤ L, ∀ i j : Fin r, ∃ a : ℤ,
      (m : ℚ) * (aeval A (binomPoly k)) i j = (a : ℚ) := by
  intro k hk i j
  have hd : (X ^ i.val * binomPoly k).natDegree ≤ L+r := by
    apply le_trans (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_X_pow i.val).le
      (binomPoly_natDegree_le k))
    omega
  have hv : ∀ n : ℕ, ∃ a : ℤ, (X ^ i.val * binomPoly k).eval (n : ℚ) = (a : ℚ) := by
    intro n
    exact ⟨(n : ℤ) ^ i.val * (n.choose k : ℤ), by simp⟩
  obtain ⟨a, ha⟩ := binomPoly_entry_den A z j m (L+r) (fun t ht => h t ht j)
    (X ^ i.val * binomPoly k) hd hv
  rw [map_mul, Polynomial.aeval_X_pow, cyclic_pow_mul_entry A z hz upper i.val i.isLt] at ha
  exact ⟨a,ha⟩

end Ruzsa
end

-- ================================================================
-- Ruzsa.Split
-- ================================================================
section

/-!
# Splitting the matrix at infinity

A denominator bound on the cyclic row suffices: the fixed shift in the
length and the power of the leading coefficient both cost at most an
exponential factor.
-/

open Polynomial

namespace Ruzsa.EulerData

variable {r : ℕ} (S : EulerData r)

theorem upperA (i j : Fin r) (hi : i.val + 1 < r) :
    S.A i j = if i.val + 1 = j.val then 1 else 0 := by
  rw [A, Matrix.of_apply, S.upper i j hi]
  split
  · rw [coeff_natDegree, div_self]
    exact_mod_cast leadingCoeff_ne_zero.mpr S.hQ
  · simp

private theorem clear_abs_pow (d k : ℕ) (c : ℤ) (b : ℚ)
    (h : ∃ a : ℤ, ((d : ℚ) * (c : ℚ)^k) * b = (a : ℚ)) :
    ∃ a : ℤ, ((d * c.natAbs ^ k : ℕ) : ℚ) * b = (a : ℚ) := by
  obtain ⟨a, ha⟩ := h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, ← abs_pow]
  rcases le_total 0 ((c:ℚ)^k) with hp | hp
  · exact ⟨a, by rw [abs_of_nonneg hp, ha]⟩
  · exact ⟨-a, by rw [abs_of_nonpos hp, mul_neg, neg_mul, ha, Int.cast_neg]⟩

private theorem growth_shift (d L C B r : ℕ) (hL : 1 ≤ L)
    (h : (d : ℝ) ≤ Real.exp ((C : ℝ) * ((L+r : ℕ) : ℝ))) :
    ((d * B ^ (L+r) : ℕ) : ℝ) ≤
      Real.exp ((((C:ℝ) + B) * (1 + r)) * L) := by
  have hB : (B:ℝ) ≤ Real.exp (B:ℝ) := by linarith [Real.add_one_le_exp B]
  have hshift : ((L+r:ℕ) : ℝ) ≤ (1+(r:ℝ))*L := by
    exact_mod_cast (show L+r ≤ (1+r)*L by nlinarith)
  rw [Nat.cast_mul, Nat.cast_pow]
  refine (mul_le_mul h (pow_le_pow_left₀ (Nat.cast_nonneg _) hB (L+r))
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ = ((C : ℝ)+B)*((L+r:ℕ):ℝ) := by ring
    _ ≤ ((C:ℝ)+B)*((1+(r:ℝ))*L) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = _ := by ring

/-- The companion matrix at infinity has a rational linear-factor annihilator. -/
theorem split_of_first_row
    (h : ∃ C : ℕ, ∀ L : ℕ, 1 ≤ L → ∃ d : ℕ, 0 < d ∧
      (d : ℝ) ≤ Real.exp ((C:ℝ) * L) ∧ ∀ k ≤ L, ∀ j, ∃ a : ℤ,
      ((d:ℚ) * (S.Q.leadingCoeff:ℚ)^L) *
        (Polynomial.aeval S.A (binomPoly k)) S.z j = (a:ℚ)) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ,
      Polynomial.aeval S.A (∏ i, (Polynomial.X - Polynomial.C (α i))) = 0 := by
  obtain ⟨C,h⟩ := h
  let B := S.Q.leadingCoeff.natAbs
  have hB : 0 < B := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr S.hQ)
  apply matrix_vandermonde_annihilator S.A (((C:ℝ)+B)*(1+r))
  intro L hL
  obtain ⟨d, hd, hb, hints⟩ := h (L+r) (by omega)
  refine ⟨d * B^(L+r), by positivity, growth_shift d L C B r hL hb, ?_⟩
  apply cyclic_binom_den S.A S.z rfl S.upperA
  intro k hk j
  exact clear_abs_pow d (L+r) S.Q.leadingCoeff _ (hints k hk j)

end Ruzsa.EulerData
end

-- ================================================================
-- Ruzsa.PrimeGood
-- ================================================================
section

/-!
Finding a prime with a long enough plateau in the weighted-denominator bound.
-/

open Finset Filter

namespace Ruzsa

private noncomputable def wt (w : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (x+1)).filter Nat.Prime, (w p : ℝ) * Real.log p

private theorem wt_nonneg (w : ℕ → ℕ) (x : ℕ) :
    0 ≤ wt w x := by
  refine Finset.sum_nonneg fun p hp => mul_nonneg (by positivity) ?_
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

private theorem wt_mono (w : ℕ → ℕ) : Monotone (wt w) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter Nat.Prime (Finset.range_mono (Nat.succ_le_succ hxy)))
  intro p hp _
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))

/-- Every sufficiently large interval (n,4n] has prime log-mass at least n. -/
theorem log_primorial_block :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤
        Real.log (primorial (4*n)) - Real.log (primorial n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (log_primorial_lower_eventually (3/4) (by norm_num))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := hN (4*n) (by omega)
  push_cast at hl
  linarith [log_primorial_upper n,
    mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ n)]

private theorem wt_step {w : ℕ → ℕ} {D L n : ℕ} (hn : 0 < n)
    (hblock : (n : ℝ) ≤ Real.log (primorial (4*n)) - Real.log (primorial n))
    (hcap : 2*D*(4*n) ≤ L)
    (hbad : ∀ p : ℕ, p.Prime → n < p → p ≤ 4*n → L < (w p+1)*p*D) :
    (L : ℝ) ≤ 8*(D : ℝ)*(wt w (4*n) - wt w n) := by
  have hsub : (Finset.range (n+1)).filter Nat.Prime ⊆
      (Finset.range (4*n+1)).filter Nat.Prime :=
    Finset.filter_subset_filter Nat.Prime (Finset.range_mono (by omega))
  have hpt : (L : ℝ) *
        (Real.log (primorial (4*n)) - Real.log (primorial n)) ≤
      (8*(D : ℝ)*n) * (wt w (4*n) - wt w n) := by
    unfold wt
    rw [log_primorial_eq, log_primorial_eq, ← Finset.sum_sdiff_eq_sub hsub,
        ← Finset.sum_sdiff_eq_sub hsub, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hbig,hsmall⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpb,hprime⟩ := Finset.mem_filter.mp hbig
    have hnp : n < p := by
      by_contra! hle
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)
    have hpn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpb)
    have hl : L ≤ 8*D*n*w p := by
      have h := hbad p hprime hnp hpn
      have h1 := Nat.mul_le_mul_right D (Nat.mul_le_mul_left (w p+1) hpn)
      nlinarith
    have hlog : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hprime.one_le)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hlog
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_left₀ hn').mp
  linarith [mul_le_mul_of_nonneg_left hblock (by positivity : (0:ℝ) ≤ L)]

/-- A weighted prime budget leaves a prime for which the denominator chain
has enough steps to stabilize. The optional lower cutoff B is arbitrary. -/
theorem good_prime (C D B : ℕ) (hD : 0 < D) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ w : ℕ → ℕ,
      (∑ p ∈ (Finset.range (L+1)).filter Nat.Prime, (w p : ℝ) * Real.log p) ≤ (C : ℝ) * L →
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ L ∧ D * L < p^2 ∧ (w p + 1)*p*D ≤ L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 log_primorial_block
  let k : ℕ := 8*D*C + 1
  let m : ℕ := 2*D*4^k
  have hm : 0 < m := by dsimp [m]; positivity
  filter_upwards [eventually_ge_atTop ((1 + N + B + 2*D*m) * m)] with L hL
  intro w hwt
  change wt w L ≤ (C : ℝ) * L at hwt
  let n := L/m
  have hn : 1 + N + B + 2*D*m ≤ n := (Nat.le_div_iff_mul_le hm).mpr hL
  have hpos : 0 < n := by omega
  have hn2 : D * L < n^2 := by
    have h1 : L < m*(n+1) := Nat.lt_mul_div_succ L hm
    calc
      D*L < D*(m*(n+1)) := Nat.mul_lt_mul_of_pos_left h1 hD
      _ ≤ (2*D*m)*n := by nlinarith [Nat.mul_le_mul_left (D*m) hpos]
      _ ≤ n^2 := by
        have h : 2*D*m ≤ n := by omega
        simpa [pow_two] using Nat.mul_le_mul_right n h
  have hcap (i : ℕ) (hi : i ≤ k) : 2*D*(4^i*n) ≤ L := by
    calc
      2*D*(4^i*n) ≤ 2*D*(4^k*n) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) hi))
      _ = m*n := by dsimp [m]; ring
      _ ≤ L := Nat.mul_div_le L m
  have hle (i : ℕ) (hi : i ≤ k) : 4^i*n ≤ L :=
    le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*D)) (hcap i hi)
  by_contra hnone
  have hind (i : ℕ) (hi : i ≤ k) :
      (i : ℝ)*L ≤ 8*(D : ℝ)*wt w (4^i*n) := by
    induction i with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul] using
        mul_nonneg (show 0 ≤ 8*(D : ℝ) by positivity) (wt_nonneg w (4^0*n))
    | succ i ih =>
      have hni : n ≤ 4^i*n := Nat.le_mul_of_pos_left _ (by positivity)
      have hn0 : 0 < 4^i*n := hpos.trans_le hni
      have he : 4^(i+1)*n = 4*(4^i*n) := by ring
      have hc := hcap (i+1) hi
      rw [he] at hc
      have hs := hle (i+1) hi
      rw [he] at hs
      have hstep := wt_step (w:=w) hn0 (hN _ (show N ≤ 4^i*n by omega)) hc (by
        intro p hp hnp hpb
        exact Nat.lt_of_not_ge fun hlast =>
          hnone ⟨p,hp,by omega,hpb.trans hs,hn2.trans_le (Nat.pow_le_pow_left
            (show n ≤ p by omega) 2),hlast⟩)
      rw [he, Nat.cast_add, Nat.cast_one]
      linarith [ih (by omega)]
  have hfin := (hind k le_rfl).trans (mul_le_mul_of_nonneg_left
    ((wt_mono w (hle k le_rfl)).trans hwt) (show 0 ≤ 8*(D:ℝ) by positivity))
  have hL0 : (0:ℝ) < L := by
    exact_mod_cast (by have := hle 0 (by omega); simp at this; omega : 0 < L)
  dsimp [k] at hfin
  push_cast at hfin
  linarith

/-- The prime valuations used up to any cutoff cost at most the log of the
common denominator. At zero both sides are zero by mathlib's conventions. -/
theorem prime_weight_le_log (d L : ℕ) :
    (∑ p ∈ (Finset.range (L+1)).filter Nat.Prime,
        (padicValNat p d : ℝ) * Real.log p) ≤ Real.log d := by
  by_cases hd : d = 0
  · simp [hd, Nat.padicValNat_def]
  let s := (Finset.range (L+1)).filter Nat.Prime
  let f (p : ℕ) := (d.factorization p : ℝ) * Real.log p
  have hlog : (∑ p ∈ d.primeFactors, f p) = Real.log d := by
    have hdprod : (d:ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ)^d.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hd
    rw [hdprod, Real.log_prod]
    · simp only [f, Real.log_pow]
    intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)
  calc
    _ = ∑ p ∈ s, f p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [f, Nat.padicValNat_def, Nat.multiplicity_eq_factorization
        (Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ s ∩ d.primeFactors, f p := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun p hp hp' => ?_)
      have hn : ¬ p ∣ d := fun h => hp' (Finset.mem_inter.mpr
        ⟨hp, Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2,h,hd⟩⟩)
      simp [f, Nat.factorization_eq_zero_of_not_dvd hn]
    _ ≤ ∑ p ∈ d.primeFactors, f p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun p hp _ => ?_)
      exact mul_nonneg (by positivity) (Real.log_nonneg
        (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le))
    _ = _ := hlog

/-- The common-denominator version of the plateau lemma, with the extra
square margin used in the two-digit comparison. -/
theorem good_prime_of_exp (C : ℝ) (r q D B : ℕ) :
    ∀ᶠ L : ℕ in Filter.atTop, ∀ d : ℕ, (d : ℝ) ≤ Real.exp (C * L) →
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ L ∧ (p+(r+1)*L*q)*D+D < p^2 ∧
        (padicValNat p d+1)*p*(r+2) ≤ L := by
  let K : ℕ := (2+(r+1)*q)*D+(r+2)
  have hK : 0 < K := by dsimp [K]; omega
  filter_upwards [good_prime ⌈C⌉₊ K B hK, eventually_ge_atTop 1] with L hL h1
  intro d hd
  have hbd : Real.log d ≤ (⌈C⌉₊ : ℝ) * L := by
    by_cases hz : d = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      positivity
    have hp : (0:ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    exact (Real.log_le_log hp hd).trans (by
      rw [Real.log_exp]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
  obtain ⟨p,hp,hpB,hpL,hlarge,hsmall⟩ :=
    hL (fun p => padicValNat p d) ((prime_weight_le_log d L).trans hbd)
  refine ⟨p,hp,hpB,hpL,lt_of_le_of_lt ?_ hlarge,le_trans ?_ hsmall⟩
  · dsimp [K]
    nlinarith [Nat.mul_le_mul_right D hpL,
      Nat.mul_le_mul_left D h1]
  · exact Nat.mul_le_mul_left _ (by dsimp [K]; omega)

end Ruzsa
end

-- ================================================================
-- Ruzsa.PeakArithmetic
-- ================================================================
section

/-! The bounded binomial rows generate a module stable under the two digit operators.
No localization or infinite operator series are needed. -/
noncomputable section
namespace Ruzsa
open Finset

private theorem peak_nonzero_iff (p : ℕ) (b : Polynomial ℤ) :
    (∃ h, ¬(p : ℤ) ∣ b.coeff h) ↔
      b.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  constructor
  · rintro ⟨h, hh⟩ he
    apply hh
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun a : Polynomial (ZMod p) => a.coeff h) he
  · intro he
    by_contra! hall
    apply he
    ext h
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (b.coeff h) p).mpr (hall h)

private theorem peak_nonzero_mul {p : ℕ} [Fact p.Prime] {a b : Polynomial ℤ}
    (ha : ∃ h, ¬(p : ℤ) ∣ a.coeff h) (hb : ∃ h, ¬(p : ℤ) ∣ b.coeff h) :
    ∃ h, ¬(p : ℤ) ∣ (a*b).coeff h := by
  rw [peak_nonzero_iff, Polynomial.map_mul]
  exact mul_ne_zero ((peak_nonzero_iff p a).mp ha) ((peak_nonzero_iff p b).mp hb)

namespace PeakBase
variable {p r : ℕ} {B : Fin r → PowerSeries ℤ} {u v : PowerSeries ℤ}

theorem zero [Fact p.Prime] : PeakBase p B 0 := by
  refine ⟨1, (peak_nonzero_iff p 1).mpr (by simp), fun _ => 0, ?_⟩
  simp

theorem add [Fact p.Prime] (hu : PeakBase p B u) (hv : PeakBase p B v) :
    PeakBase p B (u+v) := by
  obtain ⟨b,hb,a,ha⟩ := hu
  obtain ⟨d,hd,c,hc⟩ := hv
  refine ⟨b*d, peak_nonzero_mul hb hd, fun i => a i*d + c i*b, ?_⟩
  calc
    _ = (b : PowerSeries ℤ)*u*d + (d : PowerSeries ℤ)*v*b := by
      rw [Polynomial.coe_mul]
      ring
    _ = _ := by
      rw [ha,hc,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul]
      ring

theorem mul_poly (hu : PeakBase p B u) (q : Polynomial ℤ) :
    PeakBase p B ((q : PowerSeries ℤ)*u) := by
  obtain ⟨b,hb,a,ha⟩ := hu
  refine ⟨b,hb,fun i => q*a i, ?_⟩
  rw [mul_left_comm, ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coe_mul,mul_assoc]

theorem mul_C (hu : PeakBase p B u) (c : ℤ) :
    PeakBase p B (PowerSeries.C c*u) := by
  simpa only [Polynomial.coe_C] using hu.mul_poly (Polynomial.C c)

theorem mul_X (hu : PeakBase p B u) :
    PeakBase p B (PowerSeries.X * u) := by
  simpa only [Polynomial.coe_X] using hu.mul_poly Polynomial.X

theorem neg (hu : PeakBase p B u) : PeakBase p B (-u) := by
  simpa using hu.mul_C (-1)

theorem sub [Fact p.Prime] (hu : PeakBase p B u) (hv : PeakBase p B v) :
    PeakBase p B (u-v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem sum [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, PeakBase p B (f i)) : PeakBase p B (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem cancel_poly [Fact p.Prime] {b : Polynomial ℤ}
    (hb : ∃ h, ¬(p : ℤ) ∣ b.coeff h)
    (hu : PeakBase p B ((b : PowerSeries ℤ)*u)) : PeakBase p B u := by
  obtain ⟨d,hd,a,ha⟩ := hu
  exact ⟨d*b, peak_nonzero_mul hd hb, a, by rw [Polynomial.coe_mul,mul_assoc,ha]⟩

end PeakBase

private theorem peak_bop_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ) (j : ℕ) :
    bop j (∑ i ∈ s, f i) = ∑ i ∈ s, bop j (f i) := by
  ext n
  simp only [coeff_bop,map_sum,Finset.mul_sum]

theorem peak_bop_mul (u v : PowerSeries ℤ) (j : ℕ) :
    bop j (u*v) = ∑ i ∈ Finset.range (j+1), bop i u * bop (j-i) v := by
  ext n
  rw [coeff_bop,PowerSeries.coeff_mul,map_sum,Finset.mul_sum]
  simp only [PowerSeries.coeff_mul,coeff_bop]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ij hij
  have hs : ij.1 + ij.2 = n := by simpa using hij
  subst n
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ij.1.choose a * ij.2.choose b) j]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem peak_bop_poly (q : Polynomial ℤ) (j : ℕ) :
    ∃ b : Polynomial ℤ, (b : PowerSeries ℤ) = bop j (q : PowerSeries ℤ) := by
  refine ⟨PowerSeries.trunc (q.natDegree + 1) (bop j q), ?_⟩
  ext n
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  · rename_i hn
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (show q.natDegree < n by omega)]


private theorem peak_bop_bop (g : PowerSeries ℤ) (i j : ℕ) :
    ∃ c : ℕ → ℤ, bop i (bop j g) =
      ∑ k ∈ Finset.range (i+j+1), PowerSeries.C (c k)*bop k g := by
  obtain ⟨c,hc⟩ := binomPoly_mul_newton i j
  refine ⟨c, ?_⟩
  ext n
  have hq := congrArg (fun q : Polynomial ℚ => q.eval (n:ℚ)) hc
  simp only [Polynomial.eval_mul,binomPoly_eval_nat,Polynomial.eval_finsetSum,
    Polynomial.eval_C] at hq
  have hz : (n.choose i : ℤ) * n.choose j =
      ∑ k ∈ Finset.range (i+j+1), c k * (n.choose k : ℤ) := by exact_mod_cast hq
  simp only [map_sum,PowerSeries.coeff_C_mul,coeff_bop]
  rw [← mul_assoc,hz,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem peak_bop_poly_mul {p r : ℕ} [Fact p.Prime]
    {B : Fin r → PowerSeries ℤ} (q : Polynomial ℤ) (u : PowerSeries ℤ)
    (j : ℕ) (h : ∀ l ≤ j, PeakBase p B (bop l u)) :
    PeakBase p B (bop j ((q : PowerSeries ℤ)*u)) := by
  rw [peak_bop_mul]
  apply PeakBase.sum
  intro i _
  obtain ⟨b,hb⟩ := peak_bop_poly q i
  rw [← hb]
  exact (h _ (Nat.sub_le _ _)).mul_poly _

namespace PeakBase

/-- Closure under every order up to p, using only the plateau identities. -/
theorem bop_le {p r K : ℕ} [Fact p.Prime]
    (g : PowerSeries ℤ) (k : Fin r → ℕ)
    (hk : ∀ i, k i ≤ K)
    (hbase : ∀ j ≤ K+p, PeakBase p (fun i => bop (k i) g) (bop j g))
    {u : PowerSeries ℤ} (hu : PeakBase p (fun i => bop (k i) g) u)
    (j : ℕ) (hj : j ≤ p) :
    PeakBase p (fun i => bop (k i) g) (bop j u) := by
  let B := fun i => bop (k i) g
  obtain ⟨b,hb,a,ha⟩ := hu
  have haux (i : Fin r) (l : ℕ) (hl : l ≤ p) :
      PeakBase p B (bop l (bop (k i) g)) := by
    obtain ⟨c,hc⟩ := peak_bop_bop g l (k i)
    rw [hc]
    apply PeakBase.sum
    intro z hz
    have := Finset.mem_range.mp hz
    have := hk i
    exact (hbase z (by omega)).mul_C _
  have hbu (j : ℕ) (hj : j ≤ p) : PeakBase p B (bop j ((b:PowerSeries ℤ)*u)) := by
    rw [ha,peak_bop_sum]
    apply PeakBase.sum
    intro i _
    exact peak_bop_poly_mul (a i) _ j (fun l hl => haux i l (hl.trans hj))
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    apply PeakBase.cancel_poly hb
    have H := hbu j hj
    rw [peak_bop_mul,Finset.sum_range_succ',bop_zero,Nat.sub_zero] at H
    have htail : PeakBase p B (∑ i ∈ Finset.range j,
        bop (i+1) (b : PowerSeries ℤ) * bop (j-(i+1)) u) := by
      apply PeakBase.sum
      intro i hi
      obtain ⟨q,hq⟩ := peak_bop_poly b (i+1)
      rw [← hq]
      have := Finset.mem_range.mp hi
      exact (ih (j-(i+1)) (by omega) (by omega)).mul_poly _
    simpa using H.sub htail

end PeakBase
end Ruzsa
end
end

-- ================================================================
-- Ruzsa.ModTwo
-- ================================================================
section

/-!
# Recovering the second residue digit

At a common residue of two inputs, exactly one factor of the falling
product vanishes in the residue field.  Cancelling the product of the
remaining factors gives a comparison modulo the square of the prime.
-/

open Finset

namespace Ruzsa

private def fallProd (p : ℕ) (a b : ℤ) : ℤ :=
  ∏ i ∈ range p, (a - i*b)

private def fallRest (p r : ℕ) (a b : ℤ) : ℤ :=
  ∏ i ∈ (range p).erase r, (a - i*b)

private lemma fallProd_factor {p r : ℕ} (hr : r < p) (a b : ℤ) :
    fallProd p a b = (a - r*b) * fallRest p r a b := by
  exact (mul_prod_erase (range p) (fun i : ℕ => a - i*b) (mem_range.mpr hr)).symm

private lemma exists_residue {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    ∃ r : ℕ, r < p ∧ (p : ℤ) ∣ a - r*b := by
  let : Fact p.Prime := ⟨hp⟩
  have hb' : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  let x : ZMod p := (a : ZMod p) / (b : ZMod p)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hb').symm

private lemma fallProd_dvd {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    (p : ℤ) ∣ fallProd p a b := by
  obtain ⟨r, hr, hx⟩ := exists_residue hp a b hb
  rw [fallProd_factor hr]
  exact dvd_mul_of_dvd_left hx _

private lemma fallRest_unit {p r : ℕ} (hp : p.Prime) (hr : r < p)
    {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) (hx : (p : ℤ) ∣ a - r*b) :
    ¬ (p : ℤ) ∣ fallRest p r a b := by
  let : Fact p.Prime := ⟨hp⟩
  have hb' : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    sub_eq_zero] at hx
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [fallRest, Int.cast_prod, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  intro h
  have he : (i : ZMod p) = (r : ZMod p) :=
    mul_right_cancel₀ hb' ((sub_eq_zero.mp h).symm.trans hx)
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt hr] at this
  exact hne this

private lemma fallProd_lift {p : ℕ} (hp : p.Prime) {a c b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (h0 : (p : ℤ) ∣ a-c)
    (hprod : (p : ℤ)^2 ∣ fallProd p a b - fallProd p c b) :
    (p : ℤ)^2 ∣ a-c := by
  obtain ⟨r, hr, hc⟩ := exists_residue hp c b hb
  have hd : (p : ℤ) ∣ fallRest p r a b - fallRest p r c b := by
    have hx : (a : ZMod p) = (c : ZMod p) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at h0
      exact h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [fallRest, Int.cast_sub, Int.cast_prod, Int.cast_mul, hx, sub_self]
  have ha : (p : ℤ) ∣ a-r*b := by
    simpa only [sub_add_sub_cancel] using dvd_add h0 hc
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 2
    (fallRest_unit hp hr hb ha)
  have ht : (p : ℤ)^2 ∣ (c-r*b) * (fallRest p r a b - fallRest p r c b) := by
    rw [pow_two]
    exact mul_dvd_mul hc hd
  rw [fallProd_factor hr, fallProd_factor hr] at hprod
  convert dvd_sub hprod ht using 1
  ring

private lemma fallProd_rat (k : ℕ) (α : ℚ) :
    fallProd k α.num α.den * (Ring.choose α k).den =
      (α.den : ℤ)^k * (k.factorial : ℤ) * (Ring.choose α k).num := by
  have h : (fallProd k α.num α.den : ℚ) =
      (α.den : ℚ)^k * (k.factorial : ℚ) * Ring.choose α k := by
    rw [mul_assoc, factorial_mul_choose_prod]
    calc
      _ = ∏ j ∈ range k, ((α.den : ℚ) * (α - j)) := by
        simp only [fallProd, Int.cast_prod, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        refine prod_congr rfl ?_
        intro i _
        rw [mul_sub, Rat.den_mul_eq_num, mul_comm (α.den : ℚ)]
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range]
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  rw [h, mul_assoc, Rat.mul_den_eq_num]

private lemma fallProd_int (p : ℕ) (l b : ℤ) :
    fallProd p (l*b) b = b^p * (p.factorial : ℤ) * Ring.choose l p := by
  rw [mul_assoc, factorial_mul_choose_prod]
  calc
    _ = ∏ i ∈ range p, b * (l - (i : ℤ)) := by
      refine prod_congr rfl ?_
      intro i _
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

/-- Rational binomial coefficients at a p-integral input are p-integral
at the index p. -/
theorem binom_p_den {p : ℕ} (hp : p.Prime) {α : ℚ} (hα : ¬ p ∣ α.den) :
    ¬ p ∣ (Ring.choose α p).den := by
  have hb : ¬ (p : ℤ) ∣ (α.den : ℤ) := mt Int.natCast_dvd_natCast.mp hα
  obtain ⟨z, hz⟩ := fallProd_dvd hp α.num α.den hb
  have hf : p.factorial = p * (p-1).factorial := by
    simpa only [Nat.sub_add_cancel hp.pos] using Nat.factorial_succ (p-1)
  have he := fallProd_rat p α
  rw [hz, hf, Nat.cast_mul] at he
  have hdet : z * (Ring.choose α p).den =
      (α.den : ℤ)^p * ((p-1).factorial : ℤ) * (Ring.choose α p).num := by
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination he
  have hd : ((Ring.choose α p).den : ℤ) ∣ (α.den : ℤ)^p * ((p-1).factorial : ℤ) := by
    apply (Rat.isCoprime_num_den _).symm.dvd_of_dvd_mul_right
    rw [← hdet]
    exact dvd_mul_left _ _
  intro hdvd
  have he' := dvd_trans (Int.natCast_dvd_natCast.mpr hdvd) hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd he' with h | h
  · exact hb ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
  · exact (Nat.not_le.mpr (Nat.sub_lt hp.pos Nat.one_pos))
      (hp.dvd_factorial.mp (Int.natCast_dvd_natCast.mp h))

/-- First and p-th binomial digits distinguish residue classes modulo p².
The integer l is allowed to be negative. -/
theorem binom_p_lift_int {p : ℕ} (hp : p.Prime) {α : ℚ} {l : ℤ}
    (hα : ¬ p ∣ α.den)
    (h0 : (p : ℤ) ∣ l * α.den - α.num)
    (h1 : (p : ℤ) ∣ Ring.choose l p * (Ring.choose α p).den - (Ring.choose α p).num) :
    (p : ℤ)^2 ∣ l * α.den - α.num := by
  have hb : ¬ (p : ℤ) ∣ (α.den : ℤ) := mt Int.natCast_dvd_natCast.mp hα
  apply fallProd_lift hp hb h0
  have hden : ¬ (p : ℤ) ∣ ((Ring.choose α p).den : ℤ) :=
    mt Int.natCast_dvd_natCast.mp (binom_p_den hp hα)
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right 2 hden
  rw [sub_mul, fallProd_rat, fallProd_int]
  have hf : (p : ℤ) ∣ (p.factorial : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hp.dvd_factorial.mpr le_rfl)
  have hprod := mul_dvd_mul hf h1
  rw [pow_two]
  convert dvd_mul_of_dvd_right hprod ((α.den : ℤ)^p) using 1
  ring

theorem binom_p_lift_nat {p : ℕ} (hp : p.Prime) {α : ℚ} {l : ℕ}
    (hα : ¬ p ∣ α.den)
    (h0 : (p : ℤ) ∣ (l : ℤ) * α.den - α.num)
    (h1 : (p : ℤ) ∣ (l.choose p : ℤ) * (Ring.choose α p).den - (Ring.choose α p).num) :
    (p : ℤ)^2 ∣ (l : ℤ) * α.den - α.num := by
  apply binom_p_lift_int hp hα h0
  rw [Ring.choose_natCast]
  exact h1

end Ruzsa
end

-- ================================================================
-- Ruzsa.PeakAction
-- ================================================================
section

/-! An integer-valued filter separates any natural index which fails
to match the given finite list of rationals modulo p². -/
noncomputable section
namespace Ruzsa
open Polynomial

private theorem peak_prime {p : ℕ} [h : Fact p.Prime] : Prime (p : ℤ) := by
  rw [Int.prime_iff_natAbs_prime]
  simpa using h.out

theorem PeakIntegral.mul {F G : ℚ[X]} (hf : PeakIntegral F) (hg : PeakIntegral G) :
    PeakIntegral (F * G) := by
  intro n
  obtain ⟨a,ha⟩ := hf n
  obtain ⟨b,hb⟩ := hg n
  exact ⟨a*b, by rw [eval_mul,ha,hb,Int.cast_mul]⟩

theorem peakDiag_mul {F G : ℚ[X]} (hf : PeakIntegral F) (hg : PeakIntegral G)
    (u : PowerSeries ℤ) :
    peakDiag (F*G) u = peakDiag F (peakDiag G u) := by
  ext n
  obtain ⟨a,ha⟩ := hf n
  obtain ⟨b,hb⟩ := hg n
  simp only [coeff_peakDiag,eval_mul,ha,hb,← Int.cast_mul,Rat.num_intCast,mul_assoc]

theorem PeakAt.filter {p m : ℕ} [Fact p.Prime] {u : PowerSeries ℤ}
    (hu : PeakAt p m u) {F : ℚ[X]} (hf : ¬(p : ℤ) ∣ (F.eval (m:ℚ)).num) :
    PeakAt p m (peakDiag F u) := by
  constructor
  · rw [coeff_peakDiag]
    exact peak_prime.not_dvd_mul hf hu.1
  · intro j hj
    rw [coeff_peakDiag]
    exact dvd_mul_of_dvd_right (hu.2 j hj) _

theorem PeakAt.mul_X {p m : ℕ} {u : PowerSeries ℤ} (hu : PeakAt p m u) :
    PeakAt p (m+1) (PowerSeries.X * u) := by
  constructor
  · rw [PowerSeries.coeff_succ_X_mul]
    exact hu.1
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      rw [PowerSeries.coeff_succ_X_mul]
      exact hu.2 i (by omega)

private def peakFactor (α : ℚ) (j : ℕ) : ℚ[X] :=
  C ((Ring.choose α j).den : ℚ) * binomPoly j - C ((Ring.choose α j).num : ℚ)

private theorem peakFactor_eval (α : ℚ) (j n : ℕ) :
    (peakFactor α j).eval (n:ℚ) =
      (((n.choose j : ℤ)*(Ring.choose α j).den - (Ring.choose α j).num : ℤ):ℚ) := by
  simp [peakFactor,mul_comm]

private theorem peakFactor_dvd (α : ℚ) (j : ℕ) :
    X - C α ∣ peakFactor α j := by
  rw [Polynomial.dvd_iff_isRoot]
  unfold IsRoot peakFactor
  rw [eval_sub,eval_mul,eval_C,eval_C,binomPoly_eval,Rat.den_mul_eq_num,sub_self]

private theorem peakFactor_action (α : ℚ) (j : ℕ) (u : PowerSeries ℤ) :
    peakDiag (peakFactor α j) u =
        PowerSeries.C ((Ring.choose α j).den : ℤ) * bop j u -
        PowerSeries.C (Ring.choose α j).num * u := by
  ext n
  rw [coeff_peakDiag,peakFactor_eval,Rat.num_intCast,map_sub,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_bop]
  ring

/-- Each permitted filter is integral on naturals, survives at m, and preserves
the finite set of binomial generators after clearing a p-primitive denominator. -/
private def peakFilter {r : ℕ} (p m : ℕ) (B : Fin r → PowerSeries ℤ) (F : ℚ[X]) : Prop :=
  PeakIntegral F ∧ (¬(p : ℤ) ∣ (F.eval (m:ℚ)).num) ∧
    ∀ u, PeakBase p B u → PeakBase p B (peakDiag F u)

private theorem peakFilter_one {r p m : ℕ} [Fact p.Prime]
    {B : Fin r → PowerSeries ℤ} : peakFilter p m B 1 := by
  refine ⟨fun n => ⟨1,by simp⟩, ?_, ?_⟩
  · simpa using (peak_prime (p := p)).not_dvd_one
  · intro u hu
    have h : peakDiag 1 u = u := by ext; simp
    rwa [h]

private theorem peakFilter_mul {r p m : ℕ} [Fact p.Prime] {B : Fin r → PowerSeries ℤ}
    (F G : ℚ[X]) (hF : peakFilter p m B F) (hG : peakFilter p m B G) :
    peakFilter p m B (F*G) := by
  refine ⟨hF.1.mul hG.1, ?_, ?_⟩
  · obtain ⟨a,ha⟩ := hF.1 m
    obtain ⟨b,hb⟩ := hG.1 m
    rw [eval_mul,ha,hb,← Int.cast_mul,Rat.num_intCast]
    apply peak_prime.not_dvd_mul
    · simpa only [ha,Rat.num_intCast] using hF.2.1
    · simpa only [hb,Rat.num_intCast] using hG.2.1
  · intro u hu
    rw [peakDiag_mul hF.1 hG.1]
    exact hF.2.2 _ (hG.2.2 _ hu)

private theorem peakFilter_factor {r p m : ℕ} [hp : Fact p.Prime]
    {B : Fin r → PowerSeries ℤ}
    (hstable : ∀ u, PeakBase p B u → ∀ j ≤ p, PeakBase p B (bop j u))
    (α : ℚ) (hden : ¬p ∣ α.den)
    (hmiss : ¬(p : ℤ)^2 ∣ (m:ℤ)*α.den - α.num) :
    ∃ F : ℚ[X], X-C α ∣ F ∧ peakFilter p m B F := by
  have hsel : ∃ j ≤ p,
      ¬(p : ℤ) ∣ (m.choose j : ℤ)*(Ring.choose α j).den - (Ring.choose α j).num := by
    by_cases h0 : (p : ℤ) ∣ (m:ℤ)*α.den - α.num
    · exact ⟨p, le_rfl, fun h1 => hmiss (binom_p_lift_nat hp.out hden h0 h1)⟩
    · exact ⟨1,hp.out.one_lt.le,by simpa [Ring.choose_one_right] using h0⟩
  obtain ⟨j,hj,hmissj⟩ := hsel
  refine ⟨peakFactor α j,peakFactor_dvd α j,fun n => ⟨_,peakFactor_eval α j n⟩,?_,?_⟩
  · rwa [peakFactor_eval,Rat.num_intCast]
  · intro u hu
    rw [peakFactor_action]
    exact ((hstable u hu j hj).mul_C _).sub (hu.mul_C _)

theorem peak_separating_filter {r p m s : ℕ} [Fact p.Prime]
    {B : Fin r → PowerSeries ℤ}
    (hstable : ∀ u, PeakBase p B u → ∀ j ≤ p, PeakBase p B (bop j u))
    (α : Fin s → ℚ) (hden : ∀ i, ¬ p ∣ (α i).den)
    (hmiss : ∀ i, ¬(p : ℤ)^2 ∣ (m:ℤ)*(α i).den - (α i).num) :
    ∃ F : ℚ[X], (∏ i, (X - C (α i))) ∣ F ∧ PeakIntegral F ∧
      (¬ (p : ℤ) ∣ (F.eval (m:ℚ)).num) ∧
      ∀ u, PeakBase p B u → PeakBase p B (peakDiag F u) := by
  choose F hdiv hfilter using fun i => peakFilter_factor hstable (α i) (hden i) (hmiss i)
  refine ⟨∏ i, F i, Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hdiv i), ?_⟩
  exact Finset.prod_induction F (peakFilter p m B) peakFilter_mul peakFilter_one
    (fun i _ => hfilter i)

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Peak
-- ================================================================
section

/-!
# A degree obstruction using two certificates

Any polynomial filter annihilating the fixed rational matrix can be
followed by a shift without losing the characteristic-zero certificate.
The plateau controls the second certificate. Choosing a largest surviving
index makes it impossible to separate that index from every local exponent.
-/
noncomputable section
namespace Ruzsa
open Polynomial

/-- A nonzero coefficient modulo p admits a last surviving index. -/
theorem exists_peakAt {p n : ℕ} {g : PowerSeries ℤ}
    (hg : ∀ i ≥ p, (p:ℤ) ∣ PowerSeries.coeff i g)
    (hn : ¬ (p:ℤ) ∣ PowerSeries.coeff n g) :
    ∃ m : ℕ, n ≤ m ∧ PeakAt p m g := by
  let P := fun i => ¬ (p:ℤ) ∣ PowerSeries.coeff i g
  have hn' : n ≤ p := le_of_not_ge fun h => hn (hg n h)
  refine ⟨Nat.findGreatest P p, Nat.le_findGreatest hn' hn,
          Nat.findGreatest_spec (P:=P) hn' hn, ?_⟩
  intro j hj
  by_cases h : j ≤ p
  · exact not_not.mp (Nat.findGreatest_is_greatest (P := P) hj h)
  · exact hg j (le_of_not_ge h)

theorem peak_obstruction {p r K N s : ℕ} [Fact p.Prime]
    (g : PowerSeries ℤ) (Y : Fin r → PowerSeries ℤ)
    (k : Fin r → ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (α : Fin s → ℚ)
    (hα : Polynomial.aeval A (∏ i, (X - C (α i))) = 0)
    (hden : ∀ i, ¬p ∣ (α i).den)
    (hk : ∀ i, k i ≤ K)
    (hplatform : ∀ j ≤ K+p, PeakBase p (fun i => bop (k i) g) (bop j g))
    (htop : ∀ F, PeakIntegral F → Polynomial.aeval A F = 0 →
      ∀ u, PeakTop p Y u → PeakTop p Y (PowerSeries.X * peakDiag F u))
    (hg : PeakTop p Y g)
    (hbound : ∀ m u, PeakAt p m u → PeakTop p Y u →
        PeakBase p (fun i => bop (k i) g) u → m ≤ N)
    {n : ℕ} (hn : PeakAt p n g) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ N ∧
      ∃ i, (p:ℤ)^2 ∣ (m:ℤ)*(α i).den - (α i).num := by
  classical
  let B := fun i => bop (k i) g
  let P := fun m => ∃ u, PeakAt p m u ∧ PeakTop p Y u ∧ PeakBase p B u
  have hle (i : ℕ) (hi : P i) : i ≤ N := by
    obtain ⟨u,hu,htu,hbu⟩ := hi
    exact hbound i u hu htu hbu
  have hstart : P n := by
    refine ⟨g,hn,hg,?_⟩
    simpa only [bop_zero] using hplatform 0 (Nat.zero_le _)
  let m := Nat.findGreatest P N
  have hm : P m := Nat.findGreatest_spec (hle n hstart) hstart
  have hmmax (l : ℕ) (hml : m < l) : ¬ P l := fun hl =>
    Nat.findGreatest_is_greatest (P := P) hml (hle l hl) hl
  refine ⟨m,Nat.le_findGreatest (hle n hstart) hstart,hle m hm,?_⟩
  by_contra! hmiss
  have hstable (u) (hu : PeakBase p B u) (j : ℕ) (hj : j ≤ p) :
      PeakBase p B (bop j u) :=
    PeakBase.bop_le g k hk hplatform hu j hj
  obtain ⟨F,hdiv,hint,hF,haction⟩ := peak_separating_filter hstable α hden hmiss
  have hvanish : Polynomial.aeval A F = 0 := by
    obtain ⟨G,rfl⟩ := hdiv
    rw [map_mul,hα,zero_mul]
  obtain ⟨u,hu,htu,hbu⟩ := hm
  exact hmmax (m+1) (Nat.lt_succ_self m) ⟨PowerSeries.X * peakDiag F u,
    (hu.filter hF).mul_X, htop F hint hvanish u htu, (haction u hbu).mul_X⟩

theorem peak_small_of_dvd {p m N d : ℕ} (α : ℚ)
    (hnum : α.num.natAbs ≤ d) (hden : α.den ≤ d)
    (hm : m ≤ N) (hlarge : N*d+d < p^2)
    (h : (p:ℤ)^2 ∣ (m:ℤ)*α.den-α.num) : m ≤ d := by
  have hz : ((m:ℤ)*α.den - α.num).natAbs < p^2 := by
    refine (Int.natAbs_sub_le _ _).trans_lt ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.add_le_add (Nat.mul_le_mul hm hden) hnum).trans_lt hlarge
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hd
  have hzero : (m:ℤ)*α.den-α.num = 0 := by
    by_contra hne
    exact (Nat.not_le_of_lt hz) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd)
  have hmn := congrArg Int.natAbs (sub_eq_zero.mp hzero)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hmn
  exact (Nat.le_mul_of_pos_right m α.den_pos).trans (hmn.le.trans hnum)

theorem peak_vanish {p r K N s d : ℕ} [hp : Fact p.Prime]
    (g : PowerSeries ℤ) (Y : Fin r → PowerSeries ℤ)
    (k : Fin r → ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (α : Fin s → ℚ)
    (hα : Polynomial.aeval A (∏ i, (X - C (α i))) = 0)
    (hnum : ∀ i, (α i).num.natAbs ≤ d) (hden : ∀ i, (α i).den ≤ d)
    (hd : d < p) (hlarge : N*d+d < p^2)
    (hk : ∀ i, k i ≤ K)
    (hplatform : ∀ j ≤ K+p, PeakBase p (fun i => bop (k i) g) (bop j g))
    (htop : ∀ F, PeakIntegral F → Polynomial.aeval A F = 0 →
      ∀ u, PeakTop p Y u → PeakTop p Y (PowerSeries.X * peakDiag F u))
    (hg : PeakTop p Y g)
    (hbound : ∀ m u, PeakAt p m u → PeakTop p Y u →
        PeakBase p (fun i => bop (k i) g) u → m ≤ N)
    (hcong : ∀ i ≥ p, (p:ℤ) ∣ PowerSeries.coeff i g) :
    ∀ n > d, (p:ℤ) ∣ PowerSeries.coeff n g := by
  intro n hn
  by_contra hne
  have hden' (i) : ¬p ∣ (α i).den := fun h =>
    (Nat.not_le_of_lt ((hden i).trans_lt hd)) (Nat.le_of_dvd (α i).den_pos h)
  obtain ⟨l,hnl,hl⟩ := exists_peakAt hcong hne
  obtain ⟨m,hlm,hmN,i,hmi⟩ :=
    peak_obstruction g Y k A α hα hden' hk hplatform htop hg hbound hl
  exact (Nat.not_le_of_lt hn) (hnl.trans (hlm.trans
    (peak_small_of_dvd _ (hnum i) (hden i) hmN hlarge hmi)))

theorem tail_zero_of_arbitrarily_large_divisors {d : ℕ} {g : PowerSeries ℤ}
    (h : ∀ B : ℕ, ∃ p > B, ∀ n > d, (p:ℤ) ∣ PowerSeries.coeff n g) :
    ∀ n > d, PowerSeries.coeff n g = 0 := by
  intro n hn
  obtain ⟨p,hp,hdiv⟩ := h (PowerSeries.coeff n g).natAbs
  by_contra hne
  exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
    (by simpa using Int.natAbs_dvd_natAbs.mpr (hdiv n hn)))

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Pivot
-- ================================================================
section

/-! A bounded block of translated divided derivatives with a common denominator prime to p. -/

noncomputable section
namespace Ruzsa

open Polynomial Matrix

section Platform

/-- The constant polynomial attached to an integer prime is prime. -/
private theorem pivot_prime_C (p : ℕ) [Fact p.Prime] :
    Prime (C (p : ℤ) : ℤ[X]) :=
  Polynomial.prime_C_iff.mpr (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))

private theorem pivot_not_dvd (p : ℕ) (b : ℤ[X]) :
    ¬(C (p : ℤ) ∣ b) ↔ ∃ j, ¬(p : ℤ) ∣ b.coeff j := by
  rw [C_dvd_iff_dvd_coeff, not_forall]

/-- Cramer in row notation, including singular matrices. -/
private theorem pivot_cramer {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ[X])
    (v : Fin r → ℤ[X]) (l : Fin r) :
    W.det * v l = ∑ i, (W.updateRow i v).det * W i l := by
  have h := congrFun (Matrix.mulVec_cramer Wᵀ v) l
  simpa only [Matrix.det_transpose, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.cramer_transpose_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm

private def pivotMat {r : ℕ} (W : ℕ → Fin r → ℤ[X]) (k : Fin r → ℕ) :=
  Matrix.of fun i j => W (k i) j

private theorem pivotMat_update {r : ℕ} (W : ℕ → Fin r → ℤ[X]) (k : Fin r → ℕ)
    (i : Fin r) (j : ℕ) :
    (pivotMat W k).updateRow i (W j) = pivotMat W (Function.update k i j) := by
  ext a b
  simp only [Matrix.updateRow_apply, pivotMat, Matrix.of_apply]
  by_cases h : a = i <;> simp [h]

/-- Across each bad block the common p-divisibility of all full minors decreases. -/
private theorem pivot_descent {r : ℕ} (p : ℕ) (W : ℕ → Fin r → ℤ[X])
    (n a : ℕ) (k : Fin r → ℕ) (hk : ∀ i, k i ≤ a*p)
    (hw : ¬ C (p : ℤ) ^ (n+1) ∣ (pivotMat W k).det) :
    ∃ m t : ℕ, a ≤ m ∧ m ≤ a+n ∧
      ∃ l : Fin r → ℕ, (∀ i, l i ≤ m*p) ∧
        (¬ C (p : ℤ) ^ (t+1) ∣ (pivotMat W l).det) ∧
        ∀ u : Fin r → ℕ, (∀ i, u i ≤ (m+1)*p) →
            C (p : ℤ) ^ t ∣ (pivotMat W u).det := by
  induction n generalizing a k with
  | zero =>
    exact ⟨a, 0, le_rfl, le_rfl, k, hk, hw, fun u _ => by simp⟩
  | succ n ih =>
    by_cases hgood : ∀ u : Fin r → ℕ, (∀ i, u i ≤ (a+1)*p) →
          C (p : ℤ) ^ (n+1) ∣ (pivotMat W u).det
    · exact ⟨a, n+1, le_rfl, Nat.le_add_right _ _, k, hk, hw, hgood⟩
    · push Not at hgood
      obtain ⟨u, hu, hn⟩ := hgood
      obtain ⟨m,t,h1,h2,rest⟩ := ih (a+1) u hu hn
      exact ⟨m, t, by omega, by omega, rest⟩

private theorem pivot_init {r : ℕ} (W : ℕ → Fin r → ℤ[X]) (H : ℤ[X])
    (hinit : ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then H else 0) = ∑ j : Fin r, c j * W j.val l) :
    (pivotMat W Fin.val).det ∣ H ^ r := by
  choose c hc using hinit
  let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of c
  have he : A * pivotMat W Fin.val = H • (1 : Matrix (Fin r) (Fin r) ℤ[X]) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, A, pivotMat, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact (hc i j).symm
  apply_fun Matrix.det at he
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at he
  exact ⟨A.det, he.symm.trans (mul_comm ..)⟩

private theorem pivot_initial_power {p r d L : ℕ} [Fact p.Prime]
    (Q : ℤ[X]) (hd : d ≠ 0) (hq : ¬(p : ℤ) ∣ Q.leadingCoeff) :
    ¬ C (p : ℤ) ^ (r * padicValNat p d + 1) ∣ (C (d : ℤ) * Q ^ L) ^ r := by
  intro h
  rw [mul_pow] at h
  have hq' : ¬C (p : ℤ) ∣ Q := fun h0 =>
    hq ((C_dvd_iff_dvd_coeff _ _).mp h0 Q.natDegree)
  have hdv := (pivot_prime_C p).pow_dvd_of_dvd_mul_right _
    (fun hx => hq' ((pivot_prime_C p).dvd_of_dvd_pow
      ((pivot_prime_C p).dvd_of_dvd_pow hx))) h
  rw [← C_pow, ← C_pow, C_dvd_iff_dvd_coeff] at hdv
  have hh := hdv 0
  simp only [coeff_C_zero] at hh
  have hh' : p ^ (r * padicValNat p d + 1) ∣ d ^ r := by exact_mod_cast hh
  apply (multiplicity_dvd_iff_le (pow_ne_zero r hd)).mp at hh'
  rw [Nat.multiplicity_pow, ← Nat.padicValNat_def] at hh'
  exact (Nat.not_succ_le_self _ hh')

/-- A common denominator can be chosen for a block of p consecutive new rows. -/
theorem platform (p r L d : ℕ) [Fact p.Prime] (Q : ℤ[X]) (W : ℕ → Fin r → ℤ[X])
    (hr : r ≤ p) (hd : d ≠ 0) (hq : ¬ (p : ℤ) ∣ Q.leadingCoeff)
    (hL : (padicValNat p d + 1) * p * (r + 2) ≤ L)
    (hinit : ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then C (d : ℤ) * Q ^ L else 0) = ∑ j : Fin r, c j * W j.val l) :
    ∃ m : ℕ, 1 ≤ m ∧ (m+1)*p ≤ L ∧
      ∃ k : Fin r → ℕ, (∀ i, k i ≤ m*p) ∧
        Matrix.det (Matrix.of fun i j => W (k i) j) ≠ 0 ∧
        ∃ b : ℤ[X], (∃ h, ¬(p:ℤ) ∣ b.coeff h) ∧
          ∀ j ≤ (m+1)*p, ∃ a : Fin r → ℤ[X],
            ∀ l, b * W j l = ∑ i, a i * W (k i) l := by
  have h0 := pivot_init W _ hinit
  have hx : ¬ C (p : ℤ) ^ (r * padicValNat p d + 1) ∣ (pivotMat W Fin.val).det :=
    fun h => pivot_initial_power Q hd hq (h.trans h0)
  obtain ⟨m,t,hm,hmb,k,hk,hnd,hall⟩ := pivot_descent p W _ 1 Fin.val
    (fun i => by simpa using (le_trans i.isLt.le hr)) hx
  have hmL : (m+1)*p ≤ L := by
    calc
      _ ≤ (1 + r * padicValNat p d + 1) * p :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hmb 1)
      _ ≤ (padicValNat p d + 1) * p * (r + 2) := by nlinarith
      _ ≤ L := hL
  have hkw : ∀ i, k i ≤ (m+1)*p :=
    fun i => le_trans (hk i) (Nat.mul_le_mul_right p (Nat.le_succ m))
  obtain ⟨b,hb⟩ := hall k hkw
  have hbn : ¬ C (p : ℤ) ∣ b := by
    intro h
    apply hnd
    rw [hb, pow_succ]
    exact mul_dvd_mul (dvd_refl _) h
  have hdet : (pivotMat W k).det ≠ 0 :=
    fun h => hnd (by rw [h]; exact dvd_zero _)
  refine ⟨m,hm,hmL,k,hk,hdet,b,(pivot_not_dvd p b).mp hbn,?_⟩
  intro j hj
  have hu (i : Fin r) :
      C (p : ℤ) ^ t ∣ ((pivotMat W k).updateRow i (W j)).det := by
    rw [pivotMat_update]
    apply hall
    intro l
    by_cases h : l = i
    · simpa [h] using hj
    · simpa [h] using hkw l
  choose a ha using hu
  refine ⟨a, fun l => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero t (pivot_prime_C p).ne_zero)
  rw [← mul_assoc, ← hb, pivot_cramer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i, mul_assoc]
  rfl

end Platform

section Series

private theorem pivot_coe_sum {r : ℕ} (a : Fin r → ℤ[X]) :
    ((∑ i, a i : ℤ[X]) : PowerSeries ℤ) =
      ∑ i, (a i : PowerSeries ℤ) := by
  exact map_sum (Polynomial.coeToPowerSeries.ringHom : ℤ[X] →+* PowerSeries ℤ) a _

private theorem pivot_mulRows {r : ℕ} (H : ℤ[X]) (W : Fin r → Fin r → ℤ[X])
    (Y B : Fin r → PowerSeries ℤ)
    (hW : ∀ i, (H : PowerSeries ℤ) * B i = ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (a : Fin r → ℤ[X]) :
    (H : PowerSeries ℤ) * (∑ i, (a i : PowerSeries ℤ) * B i) =
      ∑ j, ((∑ i, a i * W i j : ℤ[X]) : PowerSeries ℤ) * Y j := by
  calc
    _ = ∑ i, (a i : PowerSeries ℤ) * ((H : PowerSeries ℤ) * B i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm ..)
    _ = ∑ i, ∑ j, (a i : PowerSeries ℤ) * ((W i j : PowerSeries ℤ) * Y j) := by
      simp_rw [hW, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [pivot_coe_sum, Finset.sum_mul, Polynomial.coe_mul, mul_assoc]

/-- The polynomial row relations give the same denominator for formal series. -/
theorem platform_base (p r L d : ℕ) [Fact p.Prime] (Q : ℤ[X]) (W : ℕ → Fin r → ℤ[X])
    (g : PowerSeries ℤ) (Y : Fin r → PowerSeries ℤ)
    (hr : r ≤ p) (hd : d ≠ 0) (hq : ¬ (p : ℤ) ∣ Q.leadingCoeff)
    (hL : (padicValNat p d + 1) * p * (r + 2) ≤ L)
    (hinit : ∀ i : Fin r, ∃ c : Fin r → ℤ[X], ∀ l : Fin r,
      (if i = l then C (d : ℤ) * Q ^ L else 0) = ∑ j : Fin r, c j * W j.val l)
    (hW : ∀ j ≤ L, ((C (d : ℤ) * Q ^ L : ℤ[X]) : PowerSeries ℤ) * bop j g =
      ∑ l, (W j l : PowerSeries ℤ) * Y l) :
    ∃ m : ℕ, 1 ≤ m ∧ (m+1)*p ≤ L ∧
      ∃ k : Fin r → ℕ, (∀ i, k i ≤ m*p) ∧
        Matrix.det (Matrix.of fun i j => W (k i) j) ≠ 0 ∧
        ∀ j ≤ (m+1)*p, PeakBase p (fun i => bop (k i) g) (bop j g) := by
  obtain ⟨m,hm,hmp,k,hk,hdet,b,hb,hrw⟩ := platform p r L d Q W hr hd hq hL hinit
  refine ⟨m,hm,hmp,k,hk,hdet,?_⟩
  intro j hj
  obtain ⟨a,ha⟩ := hrw j hj
  refine ⟨b,hb,a,?_⟩
  let H : ℤ[X] := C (d : ℤ) * Q ^ L
  have hQ : Q ≠ 0 := by
    rintro rfl
    simp at hq
  have hH : (H : PowerSeries ℤ) ≠ 0 :=
    mt Polynomial.coe_eq_zero_iff.mp
      (mul_ne_zero (C_ne_zero.mpr (Int.ofNat_ne_zero.mpr hd)) (pow_ne_zero L hQ))
  have hk' : ∀ i, k i ≤ L :=
    fun i => le_trans (hk i) (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ m)) hmp)
  apply mul_left_cancel₀ hH
  rw [pivot_mulRows H (fun i => W (k i)) Y (fun i => bop (k i) g)
      (fun i => hW (k i) (hk' i)) a]
  rw [mul_left_comm]
  change (b : PowerSeries ℤ) * (((C (d : ℤ) * Q ^ L : ℤ[X]) : PowerSeries ℤ) * bop j g) = _
  rw [hW j (hj.trans hmp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc, ← Polynomial.coe_mul, ha l]

private theorem pivot_independent {r : ℕ} (H : ℤ[X]) (W : Fin r → Fin r → ℤ[X])
    (Y B : Fin r → PowerSeries ℤ)
    (hY : ∀ P : Fin r → ℤ[X], (∑ i, (P i : PowerSeries ℤ) * Y i) = 0 → ∀ i, P i = 0)
    (hW : ∀ i, (H : PowerSeries ℤ) * B i = ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (hdet : Matrix.det (Matrix.of fun i j => W i j) ≠ 0)
    (u v : Fin r → ℤ[X])
    (huv : (∑ i, (u i : PowerSeries ℤ) * B i) = ∑ i, (v i : PowerSeries ℤ) * B i) :
    u = v := by
  let M : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
  apply Matrix.mulVec_injective_of_det_ne_zero (M := Mᵀ) (by rw [det_transpose]; exact hdet)
  have ht := congrArg (fun x => (H : PowerSeries ℤ) * x) huv
  rw [pivot_mulRows H W Y B hW u, pivot_mulRows H W Y B hW v] at ht
  have hz : ∀ j, (∑ i, u i * W i j) - ∑ i, v i * W i j = 0 := by
    apply hY (fun j => (∑ i, u i * W i j) - ∑ i, v i * W i j)
    simp only [Polynomial.coe_sub, sub_mul, Finset.sum_sub_distrib, ht, sub_self]
  funext j
  simpa only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, Matrix.of_apply,
    mul_comm] using sub_eq_zero.mp (hz j)

end Series

section Peak

open Finset.HasAntidiagonal

private theorem pivot_peak_mul {p m n : ℕ} [Fact p.Prime] {u v : PowerSeries ℤ}
    (hu : PeakAt p m u) (hv : PeakAt p n v) :
    PeakAt p (m+n) (u*v) := by
  have term (ij : ℕ × ℕ) (h : m < ij.1 ∨ n < ij.2) :
      (p:ℤ) ∣ PowerSeries.coeff ij.1 u * PowerSeries.coeff ij.2 v := by
    rcases h with h|h
    · exact dvd_mul_of_dvd_left (hu.2 _ h) _
    · exact dvd_mul_of_dvd_right (hv.2 _ h) _
  constructor
  · rw [PowerSeries.coeff_mul]
    have hmn : (m,n) ∈ antidiagonal (m+n) := mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmn]
    have hs : (p:ℤ) ∣ ∑ ij ∈ (antidiagonal (m+n)).erase (m,n),
        PowerSeries.coeff ij.1 u * PowerSeries.coeff ij.2 v := by
      apply Finset.dvd_sum
      intro ij hij
      obtain ⟨hne,hij⟩ := Finset.mem_erase.mp hij
      have hh := mem_antidiagonal.mp hij
      apply term
      by_contra! h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [dvd_add_left hs]
    exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_dvd_mul hu.1 hv.1
  · intro i hi
    rw [PowerSeries.coeff_mul]
    apply Finset.dvd_sum
    intro ij hij
    have hh := mem_antidiagonal.mp hij
    exact term ij (by omega)

private theorem pivot_poly_peak {p : ℕ} {P : ℤ[X]} (hP : ¬ C (p:ℤ) ∣ P) :
    ∃ k : ℕ, PeakAt p k (P : PowerSeries ℤ) := by
  obtain ⟨i,hi⟩ := (pivot_not_dvd p P).mp hP
  let F (j : ℕ) := ¬(p:ℤ) ∣ P.coeff j
  have hle : i ≤ P.natDegree := by
    by_contra! hh
    exact hi (by rw [coeff_eq_zero_of_natDegree_lt hh]; exact dvd_zero _)
  let _ : DecidablePred F := fun j => Classical.propDecidable (F j)
  refine ⟨Nat.findGreatest F P.natDegree, ?_, ?_⟩
  · rw [Polynomial.coeff_coe]
    exact Nat.findGreatest_spec (P := F) hle hi
  · intro j hj
    rw [Polynomial.coeff_coe]
    by_cases h : j ≤ P.natDegree
    · exact not_not.mp (Nat.findGreatest_is_greatest hj h)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j)]
      exact dvd_zero _

private theorem pivot_poly_lead {p : ℕ} {P : ℤ[X]} (hP : ¬(p:ℤ) ∣ P.leadingCoeff) :
    PeakAt p P.natDegree (P : PowerSeries ℤ) := by
  constructor
  · simpa only [Polynomial.coeff_coe, Polynomial.coeff_natDegree]
  · intro j hj
    rw [Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hj]
    exact dvd_zero _

private theorem pivot_raised_tail {p D : ℕ} {P : ℤ[X]} {u : PowerSeries ℤ}
    (hP : P.natDegree ≤ D) (hu : ∀ j ≥ p, (p:ℤ) ∣ PowerSeries.coeff j u)
    (n : ℕ) (hn : n > p+D) :
    (p:ℤ) ∣ PowerSeries.coeff n ((P : PowerSeries ℤ) * u) := by
  rw [PowerSeries.coeff_mul]
  apply Finset.dvd_sum
  intro ij hij
  have hh := mem_antidiagonal.mp hij
  rw [Polynomial.coeff_coe]
  by_cases h : p ≤ ij.2
  · exact dvd_mul_of_dvd_right (hu ij.2 h) _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < ij.1), zero_mul]
    exact dvd_zero _

private theorem pivot_extract_aux {p n : ℕ} {P : ℤ[X]}
    (h : ¬ C (p:ℤ) ^ (n+1) ∣ P) :
    ∃ k : ℕ, ∃ R : ℤ[X], P = C (p:ℤ) ^ k * R ∧ ¬ C (p:ℤ) ∣ R := by
  induction n with
  | zero =>
    exact ⟨0, P, by simp, by simpa using h⟩
  | succ n ih =>
    by_cases hh : C (p:ℤ) ^ (n+1) ∣ P
    · obtain ⟨R,hR⟩ := hh
      refine ⟨n+1, R, hR, fun hd => h ?_⟩
      rw [hR, pow_succ]
      exact mul_dvd_mul (dvd_refl _) hd
    · exact ih hh

private theorem pivot_extract {p : ℕ} [Fact p.Prime] {P : ℤ[X]} (hP : P ≠ 0) :
    ∃ k : ℕ, ∃ R : ℤ[X], P = C (p:ℤ) ^ k * R ∧ ¬ C (p:ℤ) ∣ R := by
  apply pivot_extract_aux (n := P.leadingCoeff.natAbs.factorization p)
  intro h
  rw [← C_pow, C_dvd_iff_dvd_coeff] at h
  have hh := Int.natAbs_dvd_natAbs.mpr (h P.natDegree)
  rw [coeff_natDegree, Int.natAbs_pow, Int.natAbs_natCast] at hh
  have hp : p.Prime := Fact.out
  have hn : P.leadingCoeff.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
  exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization hn).mp hh)

private theorem pivot_replaced_degree {r D : ℕ}
    (M : Matrix (Fin r) (Fin r) ℤ[X]) (P : Fin r → ℤ[X])
    (d : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ D)
    (hP : ∀ i, (P i).natDegree ≤ d) (i : Fin r) :
    (M.updateRow i P).det.natDegree ≤ d + r*D := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin r, ((if j = σ.symm i then d else 0) + D) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [Matrix.updateRow_apply, Equiv.eq_symm_apply]
      split_ifs
      · exact (hP _).trans (Nat.le_add_right _ _)
      · simpa using hM (σ j) j
    _ = d + r*D := by simp [Finset.sum_add_distrib]

end Peak

section PeakBound

private theorem pivot_scale_sum {r : ℕ} (a : ℤ[X]) (P : Fin r → ℤ[X])
    (Y : Fin r → PowerSeries ℤ) :
    (a : PowerSeries ℤ) * (∑ i, (P i : PowerSeries ℤ) * Y i) =
      ∑ i, ((a * P i : ℤ[X]) : PowerSeries ℤ) * Y i := by
  simp_rw [Finset.mul_sum, Polynomial.coe_mul, mul_assoc]

private theorem pivot_evaluation {r : ℕ} (u : PowerSeries ℤ)
    (Y B : Fin r → PowerSeries ℤ)
    (W : Fin r → Fin r → ℤ[X]) (H : ℤ[X])
    (hW : ∀ i, (H : PowerSeries ℤ) * B i = ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (c : ℤ) (q : ℤ[X]) (P : Fin r → ℤ[X])
    (ht : (c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
        ∑ i, (P i : PowerSeries ℤ) * Y i) :
    let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
    ((C c * A.det : ℤ[X]) : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
      ∑ i, ((H * (A.updateRow i P).det : ℤ[X]) : PowerSeries ℤ) * B i := by
  let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
  let h := fun i => (A.updateRow i P).det
  change ((C c * A.det : ℤ[X]) : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
      ∑ i, ((H * h i : ℤ[X]) : PowerSeries ℤ) * B i
  rw [← pivot_scale_sum H h B, pivot_mulRows H W Y B hW h]
  have hc : ((C c : ℤ[X]) : PowerSeries ℤ) = (c : PowerSeries ℤ) := by
    rw [Polynomial.coe_C]
    exact map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) c
  rw [Polynomial.coe_mul, hc]
  calc
    _ = (A.det : PowerSeries ℤ) * ((c : PowerSeries ℤ) * (q : PowerSeries ℤ) * u) := by ring
    _ = _ := by
      rw [ht, pivot_scale_sum A.det P Y]
      apply Finset.sum_congr rfl
      intro i _
      rw [pivot_cramer]
      rfl

/-- Cancel exactly the local content, without changing the top degree of q modulo p. -/
private theorem pivot_cancel_power {p r d : ℕ} [Fact p.Prime]
    (u : PowerSeries ℤ) (B : Fin r → PowerSeries ℤ)
    (A q : ℤ[X]) (R : Fin r → ℤ[X])
    (hA : A ≠ 0)
    (hR : ∀ i, (R i).natDegree ≤ d)
    (hB : ∀ P Q : Fin r → ℤ[X],
      (∑ i, (P i : PowerSeries ℤ) * B i) = ∑ i, (Q i : PowerSeries ℤ) * B i → P = Q)
    (hbase : PeakBase p B u)
    (ht : (A : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
      ∑ i, (R i : PowerSeries ℤ) * B i) :
    ∃ a : ℤ[X], (¬ C (p:ℤ) ∣ a) ∧
      ∃ V : Fin r → ℤ[X], (∀ i, (V i).natDegree ≤ d) ∧
        (a : PowerSeries ℤ) * (q : PowerSeries ℤ) * u =
          ∑ i, (V i : PowerSeries ℤ) * B i := by
  obtain ⟨b,hb,v,hv⟩ := hbase
  obtain ⟨k,a,ha,ha'⟩ := pivot_extract (p := p) hA
  have hm : (fun i => b * R i) = fun i => (A*q) * v i := by
    apply hB
    rw [← pivot_scale_sum b R B, ← pivot_scale_sum (A*q) v B, ← ht, ← hv,
      Polynomial.coe_mul]
    ring
  have hv' (i : Fin r) : C (p:ℤ) ^ k ∣ R i := by
    apply (pivot_prime_C p).pow_dvd_of_dvd_mul_left k ((pivot_not_dvd p b).mpr hb)
    have h := congrFun hm i
    change b * R i = (A * q) * v i at h
    rw [h, ha]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  choose V hV using hv'
  have hne := pow_ne_zero k (pivot_prime_C p).ne_zero
  refine ⟨a, ha', V, fun i => ?_, ?_⟩
  · have h := hR i
    rw [hV i, ← Polynomial.C_pow, natDegree_C_mul (by
      exact pow_ne_zero _ (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).ne_zero)] at h
    exact h
  · apply mul_left_cancel₀ (show ((C (p:ℤ) ^ k : ℤ[X]) : PowerSeries ℤ) ≠ 0 from
      mt Polynomial.coe_eq_zero_iff.mp hne)
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.coe_mul, ← ha, ht,
      pivot_scale_sum (C (p:ℤ)^k) V B]
    simp_rw [hV]

/-- At the relevant pole, a Cramer relation can increase the last surviving index
by at most the degree of the determinant, plus the degree of its common denominator. -/
theorem peak_bound (p r D m : ℕ) [Fact p.Prime]
    (u : PowerSeries ℤ) (Y B : Fin r → PowerSeries ℤ)
    (W : Fin r → Fin r → Polynomial ℤ) (H : Polynomial ℤ)
    (hY : ∀ P : Fin r → Polynomial ℤ,
      (∑ i, (P i : PowerSeries ℤ) * Y i) = 0 → ∀ i, P i = 0)
    (hW : ∀ i, (H : PowerSeries ℤ) * B i =
      ∑ j, (W i j : PowerSeries ℤ) * Y j)
    (hdet : Matrix.det (Matrix.of fun i j => W i j) ≠ 0)
    (hdeg : ∀ i j, (W i j).natDegree ≤ D)
    (hH : H ≠ 0 ∧ H.natDegree ≤ D)
    (hg : ∀ j, ∀ i ≥ p, (p:ℤ) ∣ PowerSeries.coeff i (B j))
    (hu : PeakAt p m u) (htop : PeakTop p Y u) (hbase : PeakBase p B u) :
    m ≤ p + (r+1)*D := by
  obtain ⟨c,q,hc,hq,P,hP,ht⟩ := htop
  let A : Matrix (Fin r) (Fin r) ℤ[X] := Matrix.of W
  let R (i : Fin r) := H * (A.updateRow i P).det
  have hR (i : Fin r) : (R i).natDegree ≤ q.natDegree + (r+1)*D := by
    apply natDegree_mul_le.trans
    have hx := pivot_replaced_degree A P q.natDegree hdeg hP i
    have hh := hH.2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have ht' := pivot_evaluation u Y B W H hW c q P ht
  obtain ⟨a,ha,V,hV,hUV⟩ := pivot_cancel_power u B (C c * A.det) q R
    (mul_ne_zero (C_ne_zero.mpr hc) hdet) hR
    (pivot_independent H W Y B hY hW hdet) hbase ht'
  obtain ⟨k,hk⟩ := pivot_poly_peak ha
  have hn := (pivot_peak_mul (pivot_peak_mul hk (pivot_poly_lead hq)) hu).1
  by_contra! hl
  apply hn
  rw [hUV, map_sum]
  apply Finset.dvd_sum
  intro i _
  exact pivot_raised_tail (hV i) (hg i) _ (by omega)

end PeakBound

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Endgame
-- ================================================================
section

/-! Extract the index cutoff from a split annihilator and a common row bound. -/
noncomputable section
namespace Ruzsa.EulerData
open Polynomial

private theorem endgame_bound {s : ℕ} (α : Fin s → ℚ) :
    ∃ D : ℕ, (∀ i, (α i).num.natAbs ≤ D) ∧ ∀ i, (α i).den ≤ D := by
  let w := fun i => (α i).num.natAbs + (α i).den
  have h (i : Fin s) : w i ≤ ∑ j, w j :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨∑ i, w i, fun i => (Nat.le_add_right _ _).trans (h i),
    fun i => (Nat.le_add_left _ _).trans (h i)⟩

private theorem endgame_not_dvd {p : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hp : z.natAbs < p) : ¬ (p:ℤ) ∣ z := by
  intro hd
  have h : p ∣ z.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h)

variable {r : ℕ} (S : EulerData r)

/-- Vanishing of the Newton-transform tail under the algebraic hypotheses. -/
theorem tail_zero
    (hrb : S.RowBound)
    (hα : ∃ s : ℕ, ∃ α : Fin s → ℚ,
      Polynomial.aeval S.A (∏ i, (X - Polynomial.C (α i))) = 0)
    (hmod : ∀ p : ℕ, p.Prime → ∀ n ≥ p, (p:ℤ) ∣ PowerSeries.coeff n S.g)
    (htop : ∀ p : ℕ, p.Prime → ¬ (p:ℤ) ∣ S.Q.leadingCoeff →
      ∀ F, PeakIntegral F → Polynomial.aeval S.A F = 0 →
      ∀ u, PeakTop p S.Y u → PeakTop p S.Y (PowerSeries.X * peakDiag F u))
    (hg : ∀ p : ℕ, p.Prime → PeakTop p S.Y S.g) :
    ∃ D : ℕ, ∀ n ≥ D, PowerSeries.coeff n S.g = 0 := by
  obtain ⟨s,α,hα⟩ := hα
  obtain ⟨D,hnum,hden⟩ := endgame_bound α
  obtain ⟨C₀,hrows⟩ := hrb
  refine ⟨D+1, ?_⟩
  suffices htail : ∀ n > D, PowerSeries.coeff n S.g = 0 from
    fun n hn => htail n (by omega)
  apply tail_zero_of_arbitrarily_large_divisors
  intro B
  obtain ⟨L,hL,hpick⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    (good_prime_of_exp (C₀ : ℝ) r S.Q.natDegree D
      (B + r + D + S.Q.leadingCoeff.natAbs))).exists
  obtain ⟨d,hd,hsize,W,hW,hdeg⟩ := hrows L hL
  obtain ⟨p,hp,hcut,hpL,hlarge,hv⟩ := hpick d hsize
  let : Fact p.Prime := ⟨hp⟩
  have hq : ¬ (p:ℤ) ∣ S.Q.leadingCoeff :=
    endgame_not_dvd (Polynomial.leadingCoeff_ne_zero.mpr S.hQ) (by omega)
  have hinit := S.rows_initial hW (by omega)
  obtain ⟨t,ht,htL,k,hk,hdet,hplat⟩ :=
    platform_base p r L d S.Q W S.g S.Y (by omega) hd.ne' hq hv hinit hW
  have hkL (i) : k i ≤ L :=
    (hk i).trans ((Nat.mul_le_mul_right _ (Nat.le_succ t)).trans htL)
  rw [Nat.add_mul, Nat.one_mul] at hplat
  let H : ℤ[X] := Polynomial.C (d : ℤ) * S.Q ^ L
  have hH : H ≠ 0 ∧ H.natDegree ≤ L * S.Q.natDegree := by
    refine ⟨mul_ne_zero (C_ne_zero.mpr (Int.ofNat_ne_zero.mpr hd.ne')) (pow_ne_zero _ S.hQ),
      Polynomial.natDegree_mul_le.trans ?_⟩
    rw [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_pow]
  have hkg (j : Fin r) (i : ℕ) (hi : i ≥ p) :
      (p:ℤ) ∣ PowerSeries.coeff i (bop (k j) S.g) := by
    rw [coeff_bop]
    exact dvd_mul_of_dvd_right (hmod p hp i hi) _
  rw [Nat.mul_assoc (r+1) L] at hlarge
  refine ⟨p,by omega,peak_vanish S.g S.Y k S.A α hα hnum hden (by omega)
    hlarge hk hplat (htop p hp hq) (hg p hp) ?_ (hmod p hp)⟩
  intro m u hu htu hbu
  exact peak_bound p r _ m u S.Y (fun i => bop (k i) S.g)
    (fun i => W (k i)) H S.indep (fun i => hW (k i) (hkL i)) hdet
    (fun i j => hdeg (k i) (hkL i) j) hH hkg hu htu hbu

end Ruzsa.EulerData
end
end

-- ================================================================
-- Ruzsa.Growth
-- ================================================================
section

/-!
Converting root-growth hypotheses to the exponential envelope, and the
corresponding estimates at the endpoint e.
-/

open Filter Finset
open scoped ENNReal Topology

namespace Ruzsa

/-- A real exponential envelope on a tail can be made global, with strictly
positive exponent less than one. -/
theorem growth_of_eventually_exp (a : ℕ → ℤ) {A t : ℝ} (ht : t < 1)
    (ha : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| ≤ Real.exp (A + t*n)) :
    ∃ B s : ℝ, 0 < s ∧ s < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+s*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  obtain ⟨s,hs,hs1⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num) ht)
  obtain ⟨hs0,hts⟩ := max_lt_iff.mp hs
  let U := ∑ n ∈ range N, |(a n : ℝ)|
  refine ⟨max A U,s,hs0,hs1,fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hu : |(a n : ℝ)| ≤ U :=
      Finset.single_le_sum (f:= fun i => |(a i : ℝ)|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr hn)
    exact (hu.trans (le_max_right A U)).trans (by
      linarith [Real.add_one_le_exp (max A U+s*n), mul_nonneg hs0.le (Nat.cast_nonneg n)])
  · apply (hN n hn).trans
    exact Real.exp_le_exp.mpr
      (add_le_add (le_max_left A U) (mul_le_mul_of_nonneg_right hts.le (by positivity)))

/-- Textbook geometric growth with a constant factor, only required on a tail. -/
theorem growth_of_geometric (a : ℕ → ℤ) {C x : ℝ}
    (_hC : 0 ≤ C) (hx : 0 ≤ x) (hxe : x < Real.exp 1)
    (ha : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| ≤ C * x^n) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  obtain ⟨y,hy,hye⟩ := exists_between (max_lt he hxe)
  obtain ⟨hy1,hxy⟩ := max_lt_iff.mp hy
  have hy0 : 0 < y := by linarith
  apply growth_of_eventually_exp a (A:=C) (t:=Real.log y)
    ((Real.log_lt_iff_lt_exp hy0).mpr hye)
  filter_upwards [ha] with n hn
  refine hn.trans ?_
  rw [Real.exp_add, mul_comm (Real.log y),Real.exp_natCast_mul,Real.exp_log hy0]
  exact mul_le_mul (by linarith [Real.add_one_le_exp C]) (pow_le_pow_left₀ hx hxy.le n)
    (by positivity) (Real.exp_pos _).le

/-- The nth-root tail test. The value assigned at index zero is immaterial. -/
theorem growth_of_eventually_root (a : ℕ → ℤ) {x : ℝ} (hx : 0 ≤ x)
    (hxe : x < Real.exp 1)
    (ha : ∀ᶠ n : ℕ in atTop, |(a n : ℝ)| ^ (1 / (n : ℝ)) ≤ x) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  apply growth_of_geometric a (C:=1) (by norm_num) hx hxe
  filter_upwards [ha,eventually_gt_atTop 0] with n hn hn0
  rw [one_div] at hn
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hn n
  rw [Real.rpow_inv_natCast_pow (abs_nonneg _) hn0.ne'] at h
  simpa only [one_mul] using h

/-- A real-valued limsup is used only together with its boundedness hypothesis. -/
theorem growth_of_real_limsup (a : ℕ → ℤ)
    (hb : BddAbove (Set.range (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ)))))
    (h : Filter.limsup (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ))) atTop < Real.exp 1) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  obtain ⟨x,hx,hxe⟩ := exists_between (max_lt (Real.exp_pos 1) h)
  obtain ⟨hx0,hx'⟩ := max_lt_iff.mp hx
  apply growth_of_eventually_root a hx0.le hxe
  obtain ⟨b,hb⟩ := hb
  have hm : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => |(a n : ℝ)| ^ (1/(n:ℝ))) :=
    isBoundedUnder_of_eventually_le (a:=b) (Eventually.of_forall fun n => hb ⟨n,rfl⟩)
  exact (eventually_lt_of_limsup_lt hx' hm).mono (fun _ hi => hi.le)

/-- The extended-real root limsup needs no a priori boundedness assumption. -/
theorem growth_of_limsup (a : ℕ → ℤ)
    (h : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ B t : ℝ, 0 < t ∧ t < 1 ∧ ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B+t*n) := by
  obtain ⟨x,hx,hxe⟩ := exists_between h
  have hxf : x ≠ ∞ := ne_of_lt (hxe.trans_le le_top)
  have hxlt : x.toReal < Real.exp 1 := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      (ENNReal.toReal_lt_toReal hxf ENNReal.ofReal_ne_top).mpr hxe
  apply growth_of_eventually_root a ENNReal.toReal_nonneg hxlt
  filter_upwards [eventually_lt_of_limsup_lt hx] with n hn
  have hreal := ENNReal.toReal_mono hxf hn.le
  simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Nat.cast_natAbs, Int.cast_abs]
    using hreal

/-- All positive moduli immediately imply the prime-modulus hypothesis. -/
theorem primary_of_congruence (a : ℕ → ℤ)
    (h : ∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n) :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n :=
  fun p _ n => h p n

/-- The same implication in modular-equality notation. -/
theorem primary_modEq_of_congruence (a : ℕ → ℤ)
    (h : ∀ k n : ℕ, 0 < k → (k : ℤ) ∣ a (n+k) - a n) :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, a (n+p) ≡ a n [ZMOD p] :=
  fun p hp n => (Int.modEq_iff_dvd.mpr (h p n hp.pos)).symm

/-- Multiplicative errors by a factor between one and two disappear
upon taking nth roots. -/
theorem root_tendsto_sandwich (a : ℕ → ℤ) {b : ℕ → ℕ}
    (hp : ∀ n, 0 < b n)
    (hb : Tendsto (fun n : ℕ => Real.log (b n) / n) atTop (𝓝 1))
    (ha : ∀ᶠ n : ℕ in atTop, b n ≤ (a n).natAbs ∧ (a n).natAbs ≤ 2 * b n) :
    Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1)) := by
  have ht : Tendsto (fun n : ℕ =>
      Real.log (b n) / (n:ℝ) + Real.log 2 / n) atTop (𝓝 1) := by
    simpa using hb.add (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log 2))
  have hu : Tendsto (fun n : ℕ => Real.log (a n).natAbs / n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht
    · filter_upwards [ha] with n hn
      exact div_le_div_of_nonneg_right (Real.log_le_log
        (by exact_mod_cast hp n) (by exact_mod_cast hn.1)) (Nat.cast_nonneg n)
    · filter_upwards [ha] with n hn
      have ha0 : (0 : ℝ) < (a n).natAbs := by exact_mod_cast (hp n).trans_le hn.1
      have hn' : ((a n).natAbs:ℝ) ≤ 2*(b n:ℝ) := by exact_mod_cast hn.2
      have hlog := Real.log_le_log ha0 hn'
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (hp n).ne')] at hlog
      rw [← add_div, add_comm]
      exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
  refine hu.rexp.congr' ?_
  filter_upwards [ha] with n hn
  have ha0 : (0 : ℝ) < (a n).natAbs := by exact_mod_cast (hp n).trans_le hn.1
  rw [Real.rpow_def_of_pos ha0, one_div, div_eq_mul_inv]

theorem root_tendsto_lcmUpto_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, Nat.lcmUpto n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * Nat.lcmUpto n) :
    Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1)) :=
  root_tendsto_sandwich a Nat.lcmUpto_pos Nat.tendsto_log_lcmUpto_div_atTop h

theorem root_tendsto_primorial_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, primorial n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * primorial n) :
    Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1)) :=
  root_tendsto_sandwich a primorial_pos Nat.tendsto_log_primorial_div_atTop h

theorem limsup_root_eq_of_tendsto (a : ℕ → ℤ)
    (h : Tendsto (fun n : ℕ => ((a n).natAbs : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp 1))) :
    Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) := by
  have ht := ENNReal.tendsto_ofReal h
  have h' : Tendsto (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp 1))) := by
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ENNReal.ofReal_natCast]
  exact h'.limsup_eq

theorem limsup_lcmUpto_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, Nat.lcmUpto n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * Nat.lcmUpto n) :
    Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) :=
  limsup_root_eq_of_tendsto a (root_tendsto_lcmUpto_sandwich a h)

theorem limsup_primorial_sandwich (a : ℕ → ℤ)
    (h : ∀ᶠ n : ℕ in atTop, primorial n ≤ (a n).natAbs ∧
      (a n).natAbs ≤ 2 * primorial n) :
    Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) :=
  limsup_root_eq_of_tendsto a (root_tendsto_primorial_sandwich a h)

end Ruzsa
end

-- ================================================================
-- Ruzsa.Proof
-- ================================================================
section

/-!
# Ruzsa's congruence-preserving sequences conjecture

We work with the stronger prime-step hypothesis. The bridge from the
leading row bound to a split annihilator, then from the latter to a
polynomial sequence, uses only the modules imported above.

The strict growth condition uses the extended nonnegative real limsup.
This ensures that unbounded root sequences cannot meet the hypothesis.
-/

noncomputable section
open Polynomial Matrix Filter
open scoped ENNReal

namespace Ruzsa

namespace EulerData
variable {r : ℕ} (S : EulerData r)

/-- Both the differentiated row and its common-denominator representative
give the same value at infinity, by independence of the companion basis. -/
theorem split_of_rowBound (hreg : S.Regular) (hrb : S.RowBound) :
    ∃ s : ℕ, ∃ α : Fin s → ℚ,
      aeval S.A (∏ i, (X - Polynomial.C (α i))) = 0 := by
  obtain ⟨p,hlarge,hp⟩ := Nat.exists_infinite_primes (S.Q.leadingCoeff.natAbs+1)
  let : Fact p.Prime := ⟨hp⟩
  have hQ0 : S.Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr S.hQ
  have hQ : (S.Q.leadingCoeff : ℚ) ≠ 0 := by exact_mod_cast hQ0
  have hq : ¬ (p : ℤ) ∣ S.Q.leadingCoeff := by
    intro h
    have hh : p ∣ S.Q.leadingCoeff.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hQ0) hh)) hlarge
  obtain ⟨C,h⟩ := hrb
  apply S.split_of_first_row
  refine ⟨C, fun L hL => ?_⟩
  obtain ⟨d, hd, hsize, W, hw, hdeg⟩ := h L hL
  refine ⟨d, hd, hsize, fun k hk j => ?_⟩
  have h₁ := S.top_bop hreg hq (S.top_first p) k
  have h₂ := S.top_of_rows hq hd hw hdeg k hk
  have he := S.top_unique h₁ h₂
  rw [Matrix.single_vecMul, one_smul] at he
  have hentry : (aeval S.A (binomPoly k)) S.z j =
      ((W k j).coeff (L*S.Q.natDegree) : ℚ) /
        ((d : ℚ) * (S.Q.leadingCoeff : ℚ)^L) := congrFun he j
  refine ⟨(W k j).coeff (L*S.Q.natDegree), ?_⟩
  rw [hentry]
  exact mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero L hQ))

/-- A controlled system whose Newton coefficients die modulo each
prime from that prime on has a terminating sequence of coefficients. -/
theorem terminate (hc : Controlled S.g)
    (hm : ∀ p : ℕ, p.Prime → ∀ n ≥ p, (p:ℤ) ∣ PowerSeries.coeff n S.g) :
    ∃ D : ℕ, ∀ n ≥ D, PowerSeries.coeff n S.g = 0 := by
  have hb := S.sumBound_of_controlled hc
  have hr := S.regular_of_sumBound hb
  have hrows := S.rowBound_of_clear hr (S.common_dvd_raw hb)
  apply S.tail_zero hrows (S.split_of_rowBound hr hrows) hm
  · intro p hp hq
    let : Fact p.Prime := ⟨hp⟩
    exact S.peakTop_action hr hq
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨c,q,hc',hq,P,hP,he,-⟩ := S.top_first p
    exact ⟨c,q,hc',hq,P,hP,he⟩

end EulerData

theorem controlled_vanish (g : PowerSeries ℤ) (hc : Controlled g)
    (hm : ∀ p : ℕ, p.Prime → ∀ n ≥ p, (p:ℤ) ∣ PowerSeries.coeff n g) :
    ∃ D : ℕ, ∀ n ≥ D, PowerSeries.coeff n g = 0 := by
  by_cases hg : g = 0
  · exact ⟨0, fun n _ => by simp [hg]⟩
  obtain ⟨r,S,hS⟩ := system_of_controlled g hg hc (theta_short g)
  rw [← hS] at hc hm ⊢
  exact S.terminate hc hm

/-- The exponential-majorant form with only prime-step congruences. -/
theorem primary_exp (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (B t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hg : ∀ n : ℕ, |(a n : ℝ)| ≤ Real.exp (B + t*n)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  have h := controlled_of_primary a B t ht ht1 ha hg
  apply polynomial_of_eventually_newton_zero
  have hm : ∀ p : ℕ, p.Prime → ∀ n ≥ p,
      (p : ℤ) ∣ PowerSeries.coeff n (PowerSeries.mk (newton a)) := by
    intro p hp n hn
    rw [PowerSeries.coeff_mk]
    exact prime_dvd_newton a ha hp hn
  simpa only [PowerSeries.coeff_mk] using controlled_vanish _ h hm

/-- Delaygue–Rivoal, Conjecture 2 (primary pseudo-polynomials).
The conclusion is for every nonnegative index. -/
theorem primary_pseudo_polynomial (a : ℕ → ℤ)
    (ha : ∀ p : ℕ, p.Prime → ∀ n : ℕ, (p : ℤ) ∣ a (n+p) - a n)
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) := by
  obtain ⟨B,t,ht,ht1,h⟩ := growth_of_limsup a hg
  exact primary_exp a ha B t ht ht1 h

/-- Ruzsa's original conjecture for congruence-preserving sequences. -/
theorem ruzsa_conjecture (a : ℕ → ℤ)
    (ha : ∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n)
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : ℚ[X], ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ) :=
  primary_pseudo_polynomial a (primary_of_congruence a ha) hg

end Ruzsa
end
end

-- ================================================================
-- Ruzsa.Sharpness
-- ================================================================
section

/-!
An endpoint example for all moduli, independent of the rigidity theorem.
The coefficient at level n is a multiple of lcm(1,...,n). The unit diagonal
of the Newton transform lets us put the nth value in [lcm,2*lcm).
-/

open Filter Finset
open scoped ENNReal Polynomial Topology

namespace Ruzsa

/-- Multiplying the jth binomial polynomial by lcm(1,...,j) makes it
congruence preserving for every modulus, including the trivial zero step. -/
theorem endpoint_choose_dvd (k n j : ℕ) :
    (k : ℤ) ∣ (((n+k).choose j : ℤ) - n.choose j) * (Nat.lcmUpto j : ℤ) := by
  rw [Nat.add_comm n k, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, tsub_zero, one_mul, Nat.cast_add, add_sub_cancel_right,
    Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i < j := Finset.mem_range.mp hi
  have hd : i+1 ∣ Nat.lcmUpto j := by
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by omega,hi'⟩)
  have hbase : k ∣ k.choose (i+1) * (i+1) := by
    cases k with
    | zero => simp
    | succ m =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _
  have hp : (k:ℤ) ∣ (k.choose (i+1):ℤ) * (Nat.lcmUpto j : ℤ) := by
    exact_mod_cast dvd_trans hbase (Nat.mul_dvd_mul_left _ hd)
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left hp _

def endpointCoeff (n : ℕ) : ℤ :=
  let s := ∑ j : Fin n, (n.choose j.val : ℤ) * endpointCoeff j.val
  let l := (Nat.lcmUpto n : ℤ)
  l * (1 - s / l)
termination_by n
decreasing_by exact j.isLt

private theorem endpointCoeff_eq (n : ℕ) :
    endpointCoeff n = (Nat.lcmUpto n : ℤ) *
      (1 - (∑ j ∈ range n, (n.choose j : ℤ) * endpointCoeff j) / Nat.lcmUpto n) := by
  rw [endpointCoeff, ← Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℤ) * endpointCoeff j) n]

/-- A positive integer sequence at the critical growth rate. -/
def endpointSeq (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) * endpointCoeff j

theorem endpointSeq_bounds (n : ℕ) :
    (Nat.lcmUpto n : ℤ) ≤ endpointSeq n ∧
      endpointSeq n < 2 * (Nat.lcmUpto n : ℤ) := by
  let s := ∑ j ∈ range n, (n.choose j : ℤ) * endpointCoeff j
  let l := (Nat.lcmUpto n : ℤ)
  have hl : 0 < l := by dsimp [l]; exact_mod_cast Nat.lcmUpto_pos n
  have he : endpointSeq n = l + s % l := by
    rw [endpointSeq, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,one_mul,
      endpointCoeff_eq n]
    change s + l * (1 - s / l) = l + s % l
    rw [Int.emod_def]
    ring
  rw [he]
  change l ≤ l + s%l ∧ l + s%l < 2*l
  constructor <;> linarith [Int.emod_nonneg s hl.ne', Int.emod_lt_of_pos s hl]

private theorem endpointSeq_longer (n m : ℕ) (hnm : n ≤ m) :
    endpointSeq n = ∑ j ∈ range (m+1), (n.choose j : ℤ) * endpointCoeff j := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm))
  intro j hj h
  have hnj : n < j := by
    simp only [Finset.mem_range] at h
    omega
  simp [Nat.choose_eq_zero_of_lt hnj]

theorem endpointSeq_congruence (k n : ℕ) :
    (k : ℤ) ∣ endpointSeq (n+k) - endpointSeq n := by
  rw [endpointSeq_longer n (n+k) (Nat.le_add_right _ _),endpointSeq,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← sub_mul, endpointCoeff_eq j, ← mul_assoc]
  exact dvd_mul_of_dvd_left (endpoint_choose_dvd k n j) _

private theorem endpointSeq_abs (n : ℕ) :
    Nat.lcmUpto n ≤ (endpointSeq n).natAbs ∧
      (endpointSeq n).natAbs ≤ 2 * Nat.lcmUpto n := by
  obtain ⟨hlo,hhi⟩ := endpointSeq_bounds n
  have hp : 0 ≤ endpointSeq n := le_trans (Int.natCast_nonneg _) hlo
  have h : (Nat.lcmUpto n : ℤ) ≤ ((endpointSeq n).natAbs:ℤ) ∧
      ((endpointSeq n).natAbs:ℤ) ≤ 2 * (Nat.lcmUpto n : ℤ) := by
    rw [Int.natAbs_of_nonneg hp]
    exact ⟨hlo,hhi.le⟩
  exact_mod_cast h

theorem endpointSeq_root :
    Tendsto (fun n : ℕ => ((endpointSeq n).natAbs : ℝ) ^ (1/(n:ℝ))) atTop
      (𝓝 (Real.exp 1)) :=
  root_tendsto_lcmUpto_sandwich _ (Eventually.of_forall endpointSeq_abs)

theorem endpointSeq_limsup :
    Filter.limsup (fun n : ℕ => ((endpointSeq n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop =
      ENNReal.ofReal (Real.exp 1) :=
  limsup_root_eq_of_tendsto endpointSeq endpointSeq_root

private theorem polynomial_small (P : ℝ[X]) :
    Tendsto (fun n : ℕ => P.eval (n : ℝ) / (2:ℝ)^n) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval_add,add_div,add_zero] using hP.add hQ
  | monomial n a =>
    simpa only [Polynomial.eval_monomial,mul_div_assoc,mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt n (by norm_num : 1 < (2:ℝ))).const_mul a

/-- Even eventual equality to a real polynomial is impossible. -/
theorem endpointSeq_not_eventually_real (P : ℝ[X]) :
    ¬ ∀ᶠ n : ℕ in atTop, (endpointSeq n : ℝ) = P.eval (n:ℝ) := by
  intro h
  obtain ⟨n,hn,he,hlt⟩ := ((eventually_ge_atTop (7:ℕ)).and
    (h.and ((polynomial_small P).eventually_lt_const (by norm_num : (0:ℝ)<1)))).exists
  have hpow : (2:ℤ)^n ≤ endpointSeq n :=
    le_trans (by exact_mod_cast Chebyshev.two_pow_le_lcmUpto hn) (endpointSeq_bounds n).1
  have hpow' : (2:ℝ)^n ≤ (endpointSeq n : ℝ) := by exact_mod_cast hpow
  rw [he] at hpow'
  exact hlt.not_ge (by simpa only [one_mul] using
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (by simpa only [one_mul] using hpow'))

theorem endpointSeq_not_eventually_rat (P : ℚ[X]) :
    ¬ ∀ᶠ n : ℕ in atTop, (endpointSeq n : ℚ) = P.eval (n:ℚ) := by
  intro h
  apply endpointSeq_not_eventually_real (P.map (Rat.castHom ℝ))
  filter_upwards [h] with n hn
  have hr := Polynomial.eval_map_apply (p:=P) (Rat.castHom ℝ) (n : ℚ)
  rw [← hn] at hr
  simpa using hr.symm

/-- The endpoint is sharp for the original all-moduli assertion. -/
theorem ruzsa_sharpness :
    ∃ a : ℕ → ℤ,
      (∀ k n : ℕ, (k : ℤ) ∣ a (n+k) - a n) ∧
      Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop =
        ENNReal.ofReal (Real.exp 1) ∧
      ¬ ∃ P : ℚ[X], ∀ n : ℕ, (a n : ℚ) = P.eval (n:ℚ) := by
  refine ⟨endpointSeq,endpointSeq_congruence,endpointSeq_limsup,?_⟩
  rintro ⟨P,hP⟩
  exact endpointSeq_not_eventually_rat P (Eventually.of_forall hP)

end Ruzsa
end

-- External statements and axiom dependencies

open scoped ENNReal
open Filter

-- Both statements are repeated independently at the user-facing interface.
example (a : ℕ → ℤ)
    (h : ∀ n p : ℕ, p.Prime → a (n+p) ≡ a n [ZMOD p])
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨P,hP⟩ := Ruzsa.primary_pseudo_polynomial a
    (fun p hp n => Int.modEq_iff_dvd.mp (h n p hp).symm) hg
  exact ⟨P,fun n => (hP n).symm⟩

example (a : ℕ → ℤ)
    (h : ∀ n k : ℕ, 0 < k → a (n+k) ≡ a n [ZMOD k])
    (hg : Filter.limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1/(n:ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨P,hP⟩ := Ruzsa.primary_pseudo_polynomial a
    (fun p hp n => Int.modEq_iff_dvd.mp (h n p hp.pos).symm) hg
  exact ⟨P,fun n => (hP n).symm⟩

#check Ruzsa.primary_pseudo_polynomial
#check Ruzsa.ruzsa_conjecture
#check Ruzsa.ruzsa_sharpness
#print axioms Ruzsa.primary_exp
#print axioms Ruzsa.primary_pseudo_polynomial
#print axioms Ruzsa.ruzsa_conjecture
#print axioms Ruzsa.ruzsa_sharpness
