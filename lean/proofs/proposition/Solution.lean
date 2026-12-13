import Target

open scoped BigOperators Matrix

private def spectrumInt (i : Fin 10) : ℤ := if i.val < 2 then -2 else 1

private theorem spectralCoeff (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ 2) :
    0 ≤ ∑ s ∈ (Finset.univ : Finset (Fin 10)).powersetCard j,
      ∏ i ∈ s, (spectrumInt i : ℝ) := by
  have h : (0 : ℤ) ≤ ∑ s ∈ (Finset.univ : Finset (Fin 10)).powersetCard j,
      ∏ i ∈ s, spectrumInt i := by
    interval_cases j <;> decide +kernel
  exact_mod_cast h

private theorem spectralTrace :
    (∑ i : Fin 10, (spectrumInt i : ℂ)) = 4 := by
  norm_num [Fin.sum_univ_succ, spectrumInt]

private theorem spectralTraceSquare :
    (∑ i : Fin 10, (spectrumInt i : ℂ) * (spectrumInt i : ℂ)) = 16 := by
  norm_num [Fin.sum_univ_succ, spectrumInt]

private def squaredGram {m : Type*} [Fintype m] (V : Matrix m (Fin 2) ℂ) :
    Matrix m m ℂ :=
  fun i j => (Complex.normSq ((V * Vᴴ) i j) : ℂ)

private theorem squaredGram_rank {m : Type*} [Fintype m] (V : Matrix m (Fin 2) ℂ) :
    (squaredGram V).rank ≤ 4 := by
  let W : Matrix m (Fin 2 × Fin 2) ℂ := fun i pq => V i pq.1 * star (V i pq.2)
  have hfactor : squaredGram V = W * Wᴴ := by
    apply Matrix.ext
    intro i j
    change (Complex.normSq (∑ p : Fin 2, V i p * star (V j p)) : ℂ) =
      ∑ pq : Fin 2 × Fin 2,
        (V i pq.1 * star (V i pq.2)) * star (V j pq.1 * star (V j pq.2))
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Complex.star_def,
      star_add, star_mul, star_star]
    ring
  rw [hfactor]
  exact (Matrix.rank_mul_le_left W Wᴴ).trans (by simpa using Matrix.rank_le_card_width W)

private def localTwo {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (s : Finset (Fin n)) (v : Fin n → ℂ), s.card ≤ 2 →
    (∀ i, i ∉ s → v i = 0) → 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re

private theorem localTwo_pair {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) (hl : localTwo X) (i j : Fin n) :
    Complex.normSq (X i j) ≤ (X i i).re * (X j j).re := by
  have hs (k l : Fin n) : star (X k l) = X l k :=
    congrFun (congrFun hX.eq l) k
  have hdiag (k : Fin n) : (X k k).im = 0 := by
    have him := congrArg Complex.im (hs k k)
    simp at him
    linarith
  by_cases hij : i = j
  · subst j
    simp [Complex.normSq_apply, hdiag]
  have h2 (a b : ℂ) :
      0 ≤ (star a * (X i i * a + X i j * b) +
        star b * (X j i * a + X j j * b)).re := by
    let v : Fin n → ℂ := Pi.single i a + Pi.single j b
    have hv := hl {i,j} v (by simp [hij]) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [v, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2])
    simpa only [v, star_add, Pi.star_single, Matrix.mulVec_add, add_dotProduct,
      single_dotProduct, Pi.add_apply, Matrix.mulVec_single,
      Matrix.col_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] using hv
  have hI : 0 ≤ (X i i).re := by simpa using h2 1 0
  have hJ : 0 ≤ (X j j).re := by simpa using h2 0 1
  by_cases hz : (X i i).re = 0
  · have h := h2 (↑((X j j).re + 1) : ℂ) (-star (X i j))
    rw [← hs i j] at h
    have hpoly : 0 ≤ (-((X j j).re + 2)) * Complex.normSq (X i j) := by
      simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, hdiag, hz] at h ⊢
      linarith only [h]
    rw [hz, zero_mul]
    have hn : 0 ≤ (X j j).re * Complex.normSq (X i j) :=
      mul_nonneg hJ (Complex.normSq_nonneg _)
    nlinarith only [hpoly, hn]
  · have hi : 0 < (X i i).re := lt_of_le_of_ne hI (Ne.symm hz)
    have h := h2 (-(X i j)) (↑((X i i).re) : ℂ)
    rw [← hs i j] at h
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hi
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, hdiag] at h ⊢
    linarith only [h]

private theorem rigidDiagonal (X : Matrix (Fin 10) (Fin 10) ℂ)
    (hX : X.IsHermitian) (hl : localTwo X)
    (ht : X.trace = 4) (ht2 : (X * X).trace = 16)
    (hpoly : X * X = (2 : ℂ) • (1 : Matrix (Fin 10) (Fin 10) ℂ) - X) :
    (∀ i, X i i = (2/5 : ℂ)) ∧
      (∀ i j, Complex.normSq (X i j) = (2/5 : ℝ) ^ 2) := by
  let d : Fin 10 → ℝ := fun i => (X i i).re
  have hconj (i j : Fin 10) : star (X i j) = X j i :=
    congrFun (congrFun hX.eq j) i
  have hd : ∑ i, d i = 4 := by
    have h := congrArg Complex.re ht
    simpa [Matrix.trace, Matrix.diag, d, Complex.re_sum] using h
  have hrows (i : Fin 10) : ((X * X) i i).re = ∑ j, Complex.normSq (X i j) := by
    rw [Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hconj i j]
    simp [Complex.mul_re, Complex.normSq_apply]
  have hnorm : ∑ i, ∑ j, Complex.normSq (X i j) = 16 := by
    simp_rw [← hrows]
    have h := congrArg Complex.re ht2
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
  have hgap (i j : Fin 10) : 0 ≤ d i * d j - Complex.normSq (X i j) :=
    sub_nonneg.mpr (localTwo_pair X hX hl i j)
  have hrowGap (i : Fin 10) : ∑ j, (d i * d j - Complex.normSq (X i j)) =
      4 * d i - ∑ j, Complex.normSq (X i j) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, mul_comm 4]
  have hsumGap : ∑ i, ∑ j, (d i * d j - Complex.normSq (X i j)) = 0 := by
    simp_rw [hrowGap]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, hnorm]
    norm_num
  have hexact (i j : Fin 10) : Complex.normSq (X i j) = d i * d j := by
    apply (sub_eq_zero.mp ?_).symm
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg fun l _ => hgap k l)).mp hsumGap i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hgap i l)).mp h0 j (Finset.mem_univ j)
  have hdiag (i : Fin 10) : d i = 2 / 5 := by
    have hsum := hrows i
    simp_rw [hexact, ← Finset.mul_sum, hd] at hsum
    have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℂ => (M i i).re) hpoly
    simp [d] at hsum
    simp [Matrix.sub_apply, Matrix.smul_apply, Complex.sub_re] at h
    change (X i i).re = _
    linarith only [hsum, h]
  constructor
  · intro i
    apply Complex.ext
    · simpa [d] using hdiag i
    · have h := congrArg Complex.im (hconj i i)
      simp at h
      simp
      linarith only [h]
  · intro i j
    rw [hexact, hdiag i, hdiag j]
    ring

private theorem exactGram_rank (H : Matrix (Fin 10) (Fin 10) ℂ)
    (hH : ∀ i j, H i j = if i = j then (9/225 : ℂ) else 4/225) :
    H.rank = 10 := by
  have hinj : Function.Injective (H.mulVec) := by
    apply (injective_iff_map_eq_zero H.mulVecLin).mpr
    intro x hx
    have hx' : H *ᵥ x = 0 := hx
    have hrow (i : Fin 10) : (5/225 : ℂ) * x i + (4/225 : ℂ) * (∑ j, x j) = 0 := by
      have hi := congrFun hx' i
      rw [Matrix.mulVec, dotProduct] at hi
      simp only [hH, Pi.zero_apply] at hi
      have hrewrite (j : Fin 10) : (if i = j then (9/225 : ℂ) else 4/225) * x j =
          (if i = j then (5/225 : ℂ) * x j else 0) + (4/225 : ℂ) * x j := by
        split_ifs <;> ring
      simp_rw [hrewrite] at hi
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, ← Finset.mul_sum] at hi
      exact hi
    have hs : (∑ j, x j) = 0 := by
      have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 10)) = Finset.univ)
        (fun i _ => hrow i)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      linear_combination (225 / 45 : ℂ) * h
    funext i
    have hi := hrow i
    simp [hs] at hi
    simpa using hi
  have hunit : IsUnit H := Matrix.mulVec_injective_iff_isUnit.mp hinj
  simpa using Matrix.rank_of_isUnit H hunit

private theorem noLocalOrbit (U : Matrix (Fin 10) (Fin 10) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 10) ℂ) :
    ¬ localTwo (U * Matrix.diagonal (fun i => (spectrumInt i : ℂ)) * Uᴴ) := by
  intro hl
  let D := Matrix.diagonal (fun i : Fin 10 => (spectrumInt i : ℂ))
  let X := U * D * Uᴴ
  change localTwo X at hl
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hUU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hD : Dᴴ = D := by
    simp [D, Matrix.diagonal_conjTranspose]
  have hX : X.IsHermitian := by
    change Xᴴ = X
    simp [X, Matrix.conjTranspose_mul, hD, Matrix.mul_assoc]
  have hDpoly : D * D = (2 : ℂ) • (1 : Matrix (Fin 10) (Fin 10) ℂ) - D := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [D, Matrix.smul_apply, spectrumInt]
      split_ifs <;> norm_num
    · simp [D, Matrix.smul_apply, hij]
  have hX2 : X * X = U * (D * D) * Uᴴ := by
    calc
      X * X = U * (D * (Uᴴ * U) * D) * Uᴴ := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [hUU', Matrix.mul_one]
  have htrace : X.trace = 4 := by
    rw [show X = U * D * Uᴴ from rfl, Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
    simpa [D, Matrix.trace, Matrix.diag] using spectralTrace
  have htrace2 : (X * X).trace = 16 := by
    rw [hX2, Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
    simpa [D, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag] using spectralTraceSquare
  have hXpoly : X * X = (2 : ℂ) • (1 : Matrix (Fin 10) (Fin 10) ℂ) - X := by
    rw [hX2, hDpoly, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
  obtain ⟨hdiag, hnorm⟩ := rigidDiagonal X hX hl htrace htrace2 hXpoly
  let V : Matrix (Fin 10) (Fin 2) ℂ := U.submatrix id (Fin.castLE (by decide : 2 ≤ 10))
  let P : Matrix (Fin 10) (Fin 10) ℂ := Matrix.diagonal (fun i => if i.val < 2 then 1 else 0)
  have hV : V * Vᴴ = U * P * Uᴴ := by
    apply Matrix.ext
    intro i j
    simp [V, P, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  have hDsplit : D = 1 - (3 : ℂ) • P := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp [D, P, Matrix.smul_apply, spectrumInt]
      split_ifs <;> norm_num
    · simp [D, P, Matrix.smul_apply, hij]
  have hXsplit : X = 1 - (3 : ℂ) • (V * Vᴴ) := by
    change U * D * Uᴴ = _
    rw [hDsplit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU, hV]
  have hGram (i j : Fin 10) : squaredGram V i j =
      if i = j then (9/225 : ℂ) else 4/225 := by
    change (Complex.normSq ((V * Vᴴ) i j) : ℂ) = _
    have he := congrArg (fun A : Matrix (Fin 10) (Fin 10) ℂ => A i j) hXsplit
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at he
    by_cases hij : i = j
    · subst j
      simp [hdiag i] at he ⊢
      have hz : (V * Vᴴ) i i = (1/5 : ℂ) := by linear_combination he / 3
      rw [hz]
      norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]
    · simp only [ite_eq_right hij, zero_sub] at he ⊢
      have hn := hnorm i j
      rw [he, Complex.normSq_neg, Complex.normSq_mul] at hn
      have hc : Complex.normSq (3 : ℂ) = 9 := by norm_num [Complex.normSq_apply]
      rw [hc] at hn
      have hx : Complex.normSq ((V * Vᴴ) i j) = 4/225 := by linarith only [hn]
      rw [hx]
      push_cast; rfl
  have hr := squaredGram_rank V
  rw [exactGram_rank _ hGram] at hr
  omega

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨10, 2, fun i => (spectrumInt i : ℝ), by decide, by decide, spectralCoeff, ?_⟩
  rintro ⟨U, hU, h⟩
  apply noLocalOrbit U hU
  intro s v hs hv
  simpa only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum,
    mul_assoc, Complex.ofReal_intCast] using h s v hs hv
