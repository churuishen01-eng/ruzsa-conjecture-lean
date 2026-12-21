import Mathlib

/- Specification only. These three axioms are targets for con-leche --compare.
   They live in a separate environment. No proof file imports this file. -/
open Filter Polynomial
open scoped ENNReal

namespace Ruzsa

axiom primary_pseudo_polynomial (a : ℕ → ℤ)
    (steps : ∀ p : ℕ, Nat.Prime p → ∀ n : ℕ, (p : ℤ) ∣ a (n + p) - a n)
    (growth : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ)

axiom ruzsa_conjecture (a : ℕ → ℤ)
    (steps : ∀ k n : ℕ, (k : ℤ) ∣ a (n + k) - a n)
    (growth : limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop <
      ENNReal.ofReal (Real.exp 1)) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, P.eval (n : ℚ) = (a n : ℚ)

axiom ruzsa_sharpness :
    ∃ a : ℕ → ℤ, (∀ k n : ℕ, (k : ℤ) ∣ a (n + k) - a n) ∧
      limsup (fun n : ℕ => ((a n).natAbs : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop =
        ENNReal.ofReal (Real.exp 1) ∧
      ¬ ∃ P : Polynomial ℚ, ∀ n : ℕ, (a n : ℚ) = P.eval (n : ℚ)

end Ruzsa
