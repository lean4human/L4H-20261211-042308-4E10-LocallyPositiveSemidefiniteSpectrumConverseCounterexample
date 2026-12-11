import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (n k : ℕ) (eigenvalues : Fin n → ℝ),
    1 ≤ k ∧ k ≤ n ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      0 ≤ Finset.sum
        (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
        (fun s => Finset.prod s (fun i => eigenvalues i))) ∧
    ¬ (∃ U : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
        (let X := U * Matrix.diagonal (fun i => (eigenvalues i : ℂ)) *
          Matrix.conjTranspose U
         ∀ (s : Finset (Fin n)) (v : Fin n → ℂ),
           s.card ≤ k → (∀ i, i ∉ s → v i = 0) →
             0 ≤ (Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
               Finset.sum (Finset.univ : Finset (Fin n)) (fun l =>
                 star (v i) * X i l * v l))).re))
