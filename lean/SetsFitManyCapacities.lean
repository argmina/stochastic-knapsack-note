/- Section 6, Theorem 5 (d capacities, gap at least d+1): the key lemma, which sets fit.
   Items are the indices 1..N, item i has class cls i in 0..d (class d = last phase). Capacity C = 2*3^N in coordinates 0..d-1.
   Small outcome: size t i = 2*3^(N-i) in coordinates c <= cls i, else 0.
   Big outcome: the same, except size C - t i in coordinate cls i; a big item of class d never fits. -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Finset
namespace ManyCapacities

def t (N i : ℕ) : ℕ := 2 * 3 ^ (N - i)
def C (N : ℕ) : ℕ := 2 * 3 ^ N
def size (N d : ℕ) (cls : ℕ → ℕ) (big : ℕ → Bool) (i c : ℕ) : ℕ :=
  if big i then (if cls i = d then C N + 1 else if c = cls i then C N - t N i else if c < cls i then t N i else 0)
  else if c ≤ cls i then t N i else 0
def fits (N d : ℕ) (cls : ℕ → ℕ) (big : ℕ → Bool) (S : Finset ℕ) : Prop :=
  ∀ c < d, ∑ i ∈ S, size N d cls big i c ≤ C N

lemma sum_t (N m : ℕ) : ∑ k ∈ Ioc m N, t N k + 1 = 3 ^ (N - m) := by
  have g : ∀ n : ℕ, ∑ k ∈ range n, 2 * 3 ^ k + 1 = 3 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  rw [← g (N - m)]
  congr 1
  refine sum_bij' (fun k _ => N - k) (fun k _ => N - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_Ioc, mem_range] at hk ⊢; omega
  · intro k hk; simp only [mem_Ioc, mem_range] at hk ⊢; omega
  · intro k hk; simp only [mem_Ioc] at hk; omega
  · intro k hk; simp only [mem_range] at hk; omega
  · intro k _; rfl

lemma t_le (N i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ N) : 3 * t N i ≤ C N := by
  unfold t C
  have : 3 ^ N = 3 ^ (N - i) * 3 ^ i := by rw [← pow_add]; congr 1; omega
  have h3 : 3 ^ 1 ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) h1
  rw [this]; nlinarith [Nat.zero_le (3 ^ (N - i))]

lemma t_lt (N i k : ℕ) (h : k < i) (h2 : i ≤ N) : t N i < t N k := by
  unfold t
  have : 3 ^ (N - i) < 3 ^ (N - k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem which_sets_fit (N d : ℕ) (hd : 0 < d) (cls : ℕ → ℕ) (hcls : ∀ i, cls i ≤ d) (big : ℕ → Bool)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    fits N d cls big S ↔ ∀ i ∈ S, big i = true → cls i < d ∧ ∀ k ∈ S, k ≠ i → cls i ≤ cls k → i < k := by
  constructor
  · intro hf i hi hb
    have hlt : cls i < d := by
      by_contra hc
      have he : cls i = d := le_antisymm (hcls i) (not_lt.mp hc)
      have h1 := hf 0 hd
      have h2 : size N d cls big i 0 ≤ ∑ i ∈ S, size N d cls big i 0 :=
        single_le_sum (f := fun i => size N d cls big i 0) (fun _ _ => Nat.zero_le _) hi
      have h3 : size N d cls big i 0 = C N + 1 := by simp [size, hb, he]
      omega
    refine ⟨hlt, fun k hk hne hc => ?_⟩
    have hiN := mem_Icc.mp (hS hi)
    have hkN := mem_Icc.mp (hS hk)
    have h1 := hf (cls i) hlt
    have h2 : size N d cls big i (cls i) + size N d cls big k (cls i) ≤ ∑ i' ∈ S, size N d cls big i' (cls i) := by
      rw [← sum_pair (f := fun i' => size N d cls big i' (cls i)) (Ne.symm hne)]
      refine sum_le_sum_of_subset ?_
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h3 : size N d cls big i (cls i) = C N - t N i := by simp [size, hb, hlt.ne]
    have ti := t_le N i hiN.1 hiN.2
    have tk := t_le N k hkN.1 hkN.2
    have h4 : t N k ≤ size N d cls big k (cls i) := by
      unfold size; split_ifs <;> omega
    by_contra hnot
    have hki : k < i := by omega
    have := t_lt N i k hki hiN.2
    omega
  · intro h c hc
    by_cases hex : ∃ i ∈ S, big i = true ∧ cls i = c
    · obtain ⟨i, hi, hb, hic⟩ := hex
      have hiN := mem_Icc.mp (hS hi)
      have ti := t_le N i hiN.1 hiN.2
      rw [← add_sum_erase S _ hi]
      have h3 : size N d cls big i c = C N - t N i := by
        have : c ≠ d := by omega
        simp [size, hb, hic, this]
      have h4 : ∑ k ∈ S.erase i, size N d cls big k c ≤ ∑ k ∈ Ioc i N, t N k := by
        calc ∑ k ∈ S.erase i, size N d cls big k c
            ≤ ∑ k ∈ S.erase i, (if i < k then t N k else 0) := by
              refine sum_le_sum fun k hk => ?_
              obtain ⟨hne, hkS⟩ := mem_erase.mp hk
              have hi' := (h i hi hb).2 k hkS hne
              have hk' := h k hkS
              unfold size
              split_ifs with a1 a2 a3 a4 a5 a6 a7 a8 <;> first | omega | (exfalso; have := (hk' a1).1; omega) | (exfalso; have := (hk' a1).2 i hi (Ne.symm hne) (by omega); omega)
          _ = ∑ k ∈ (S.erase i).filter (fun k => i < k), t N k := by rw [sum_filter]
          _ ≤ _ := by
              refine sum_le_sum_of_subset ?_
              intro k hk
              obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
              have := mem_Icc.mp (hS (mem_of_mem_erase hk1))
              exact mem_Ioc.mpr ⟨hk2, this.2⟩
      have h5 := sum_t N i
      have h6 : t N i = 2 * 3 ^ (N - i) := rfl
      omega
    · have h4 : ∑ k ∈ S, size N d cls big k c ≤ ∑ k ∈ Ioc 0 N, t N k := by
        calc ∑ k ∈ S, size N d cls big k c ≤ ∑ k ∈ S, t N k := by
              refine sum_le_sum fun k hk => ?_
              have hk' := h k hk
              unfold size
              split_ifs with a1 a2 a3 a4 a5 <;> first | omega | (exfalso; have := (hk' a1).1; omega) | (exfalso; exact hex ⟨k, hk, a1, a3.symm⟩)
          _ ≤ _ := sum_le_sum_of_subset (by intro k hk; have := mem_Icc.mp (hS hk); exact mem_Ioc.mpr ⟨by omega, this.2⟩)
      have h5 := sum_t N 0
      have h6 : C N = 2 * 3 ^ N := rfl
      simp only [Nat.sub_zero] at h5
      omega

/-- hence at most one big item per class below d, and none of class d: at most d big items in a set that fits -/
theorem at_most_d_big (N d : ℕ) (hd : 0 < d) (cls : ℕ → ℕ) (hcls : ∀ i, cls i ≤ d) (big : ℕ → Bool)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (hf : fits N d cls big S) : (S.filter (fun i => big i = true)).card ≤ d := by
  have h := (which_sets_fit N d hd cls hcls big S hS).mp hf
  calc (S.filter (fun i => big i = true)).card ≤ (range d).card := by
        refine card_le_card_of_injOn cls ?_ ?_
        · intro i hi
          have hi' := mem_filter.mp (mem_coe.mp hi)
          exact mem_coe.mpr (mem_range.mpr (h i hi'.1 hi'.2).1)
        · intro i hi k hk hik
          have hi' := mem_filter.mp (mem_coe.mp hi)
          have hk' := mem_filter.mp (mem_coe.mp hk)
          by_contra hne
          have a := (h i hi'.1 hi'.2).2 k hk'.1 (Ne.symm hne) hik.le
          have b := (h k hk'.1 hk'.2).2 i hi'.1 hne hik.ge
          omega
    _ = d := card_range d
end ManyCapacities
#print axioms ManyCapacities.which_sets_fit
#print axioms ManyCapacities.at_most_d_big
