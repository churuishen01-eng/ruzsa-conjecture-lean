import Ruzsa.Proof
import Ruzsa.Sharpness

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
