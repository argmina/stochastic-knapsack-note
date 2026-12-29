import Mathlib

open Finset

/-- Lemma 1 of the note. Item `i` is "small" with size `s i` or "big" with size `1 - ∑_{l<i} s l`.
`S` = set of inserted items, `B ⊆ S` = those that are big. The total size is at most 1 iff nothing is big,
or exactly one item is big and it has the largest index of `S`. -/
theorem fits_iff (k : ℕ) (s : ℕ → ℝ) (hpos : ∀ i, 0 < s i)
    (hsup : ∀ j, ∑ i ∈ range j, s i < s j) (hhalf : ∑ i ∈ range k, s i < 1 / 2)
    (S B : Finset ℕ) (hS : S ⊆ range k) (hB : B ⊆ S) :
    (∑ i ∈ S \ B, s i + ∑ j ∈ B, (1 - ∑ i ∈ range j, s i) ≤ 1) ↔
      (B = ∅ ∨ ∃ j, B = {j} ∧ ∀ i ∈ S, i ≤ j) := by
  have hbig : ∀ j ∈ B, 1 / 2 < 1 - ∑ i ∈ range j, s i := by
    intro j hj
    have hjk : j < k := mem_range.mp (hS (hB hj))
    have : ∑ i ∈ range j, s i ≤ ∑ i ∈ range k, s i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hjk.le) (fun i _ _ => (hpos i).le)
    linarith
  have hsmall : 0 ≤ ∑ i ∈ S \ B, s i := sum_nonneg (fun i _ => (hpos i).le)
  constructor
  · intro h
    by_cases hB0 : B = ∅
    · exact Or.inl hB0
    right
    obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.mp hB0
    have hone : B = {j} := by
      by_contra hne
      obtain ⟨j', hj', hjj⟩ : ∃ j' ∈ B, j' ≠ j := by
        by_contra hcon
        push Not at hcon
        exact hne (eq_singleton_iff_unique_mem.mpr ⟨hj, hcon⟩)
      have hsub : ({j, j'} : Finset ℕ) ⊆ B := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : ∑ x ∈ ({j, j'} : Finset ℕ), (1 - ∑ i ∈ range x, s i) ≤ ∑ x ∈ B, (1 - ∑ i ∈ range x, s i) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => by linarith [hbig x hx])
      rw [sum_pair (Ne.symm hjj)] at h2
      linarith [hbig j hj, hbig j' hj']
    refine ⟨j, hone, ?_⟩
    intro i hi
    by_contra hij
    push Not at hij
    have hiB : i ∈ S \ B := by
      rw [hone]; simp only [mem_sdiff, mem_singleton]; exact ⟨hi, hij.ne'⟩
    have h1 : s i ≤ ∑ x ∈ S \ B, s x := single_le_sum (fun x _ => (hpos x).le) hiB
    have h2 : ∑ x ∈ range j, s x ≤ ∑ x ∈ range i, s x :=
      sum_le_sum_of_subset_of_nonneg (range_mono hij.le) (fun x _ _ => (hpos x).le)
    rw [hone, sum_singleton, ← hone] at h
    linarith [hsup i]
  · rintro (h | ⟨j, hj, hmax⟩)
    · subst h
      simp only [sdiff_empty, sum_empty, add_zero]
      have : ∑ i ∈ S, s i ≤ ∑ i ∈ range k, s i :=
        sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => (hpos i).le)
      linarith
    · subst hj
      rw [sum_singleton]
      have : ∑ i ∈ S \ {j}, s i ≤ ∑ i ∈ range j, s i := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hpos i).le)
        intro i hi
        simp only [mem_sdiff, mem_singleton] at hi
        exact mem_range.mpr (lt_of_le_of_ne (hmax i hi.1) hi.2)
      linarith

#print axioms fits_iff
