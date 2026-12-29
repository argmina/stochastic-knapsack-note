/- Section 5, Theorem 3, for integer sizes and capacity C (rational instances after scaling).
   A policy is a decision tree; Path t l : l is a (possibly shorter) root-to-node item sequence of t.
   Main: if every path suffix has value <= G at capacity C and every single item is worth <= W,
   then some path s has  C * pval t r <= sum_{x<C} val s x + r (G+W)  for every start room r <= C,
   so the policy is worth at most 2G + W. -/
import Mathlib
open Finset
namespace UpperBound

structure Item where
  v : ℝ
  p : ℕ → ℝ
  v_nonneg : 0 ≤ v
  p_nonneg : ∀ s, 0 ≤ p s
  p_sum : ∀ n, ∑ s ∈ range n, p s ≤ 1

/-- value of a fixed order at capacity r: the first overflow ends the process -/
def val : List Item → ℕ → ℝ
  | [], _ => 0
  | i :: l, r => ∑ s ∈ range (r + 1), i.p s * (i.v + val l (r - s))

inductive Policy where
  | stop : Policy
  | play : Item → (ℕ → Policy) → Policy

/-- value of an adaptive policy at capacity r; the next step sees the realised size -/
def pval : Policy → ℕ → ℝ
  | .stop, _ => 0
  | .play i k, r => ∑ s ∈ range (r + 1), i.p s * (i.v + pval (k s) (r - s))

inductive Path : Policy → List Item → Prop
  | nil (t) : Path t []
  | cons (i k s l) : Path (k s) l → Path (.play i k) (i :: l)

/-- value against a hidden uniform capacity 0,...,C-1 (times C) -/
noncomputable def hid (C : ℕ) (l : List Item) : ℝ := ∑ x ∈ range C, val l x

lemma val_nonneg (l : List Item) : ∀ r, 0 ≤ val l r := by
  induction l with
  | nil => intro r; simp [val]
  | cons i l ih =>
    intro r; simp only [val]
    exact sum_nonneg fun s _ => mul_nonneg (i.p_nonneg s) (add_nonneg i.v_nonneg (ih _))

lemma val_mono (l : List Item) : ∀ {r r' : ℕ}, r ≤ r' → val l r ≤ val l r' := by
  induction l with
  | nil => intro r r' _; simp [val]
  | cons i l ih =>
    intro r r' h; simp only [val]
    calc ∑ s ∈ range (r + 1), i.p s * (i.v + val l (r - s))
        ≤ ∑ s ∈ range (r + 1), i.p s * (i.v + val l (r' - s)) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (by have := ih (show r - s ≤ r' - s by omega); linarith) (i.p_nonneg s)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun s _ _ => mul_nonneg (i.p_nonneg s) (add_nonneg i.v_nonneg (val_nonneg l _))

/-- losing the top s capacities costs at most s G -/
lemma hid_shift (C s : ℕ) (l : List Item) (G : ℝ) (hG : val l C ≤ G) (hs : s ≤ C) :
    hid C l - s * G ≤ ∑ y ∈ range (C - s), val l y := by
  have h1 : hid C l = ∑ y ∈ range (C - s), val l y + ∑ y ∈ range s, val l (C - s + y) := by
    unfold hid; rw [← sum_range_add]; congr 2; omega
  have h2 : ∑ y ∈ range s, val l (C - s + y) ≤ s * G := by
    calc _ ≤ ∑ _y ∈ range s, G := sum_le_sum fun y hy => by
            have := mem_range.mp hy
            exact (val_mono l (by omega)).trans hG
      _ = s * G := by simp
  linarith

/-- the hidden-capacity value of i :: l, summed by the size of i -/
lemma hid_cons (C : ℕ) (i : Item) (l : List Item) :
    hid C (i :: l) = ∑ s ∈ range C, i.p s * ((C - s : ℕ) * i.v + ∑ y ∈ range (C - s), val l y) := by
  have key : ∀ C : ℕ, ∑ x ∈ range C, ∑ s ∈ range (x + 1), i.p s * (i.v + val l (x - s))
      = ∑ s ∈ range C, ∑ y ∈ range (C - s), i.p s * (i.v + val l y) := by
    intro C
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun a _ => ⟨a.2, a.1 - a.2⟩) (fun a _ => ⟨a.1 + a.2, a.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, s⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨s, y⟩ h; simp only [mem_sigma, mem_range] at h ⊢; omega
    · rintro ⟨x, s⟩ h; simp only [mem_sigma, mem_range] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨s, y⟩ h; simp
    · rintro ⟨x, s⟩ h; rfl
  unfold hid; simp only [val]; rw [key]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, sum_add_distrib]; simp

theorem hidden_capacity (C : ℕ) (G W : ℝ) (hW : 0 ≤ W) (t : Policy)
    (hG : ∀ l, Path t l → ∀ l', l' <:+ l → val l' C ≤ G)
    (hw : ∀ l, Path t l → ∀ i ∈ l, i.v * ∑ s ∈ range (C + 1), i.p s ≤ W) :
    ∀ r ≤ C, ∃ l, Path t l ∧ C * pval t r ≤ hid C l + r * (G + W) := by
  have hG0 : 0 ≤ G := by simpa [val] using hG [] (Path.nil t) [] (List.suffix_refl _)
  induction t with
  | stop => intro r _; exact ⟨[], Path.nil _, by simp [pval, hid, val]; positivity⟩
  | play i k ih =>
    intro r hr
    have ih' : ∀ s, ∃ l, Path (k s) l ∧ C * pval (k s) (r - s) ≤ hid C l + ((r - s : ℕ) : ℝ) * (G + W) :=
      fun s => ih s (fun l hl l' h => hG _ (Path.cons i k s l hl) l' (h.trans (List.suffix_cons i l)))
        (fun l hl j hj => hw _ (Path.cons i k s l hl) j (List.mem_cons_of_mem i hj)) (r - s) (by omega)
    choose f hf1 hf2 using ih'
    obtain ⟨m, _, hmax⟩ := exists_max_image (range (r + 1)) (fun s => hid C (f s)) ⟨0, by simp⟩
    set τ := f m with hτ
    have hP : Path (.play i k) (i :: τ) := Path.cons i k m τ (hf1 m)
    refine ⟨i :: τ, hP, ?_⟩
    have hτG : val τ C ≤ G := hG _ hP τ (List.suffix_cons i τ)
    have hwi : i.v * ∑ s ∈ range (C + 1), i.p s ≤ W := hw _ hP i (by simp)
    set F := ∑ s ∈ range (r + 1), i.p s with hF
    set E := ∑ s ∈ range (r + 1), i.p s * (s : ℝ) with hE
    have hF1 : F ≤ 1 := i.p_sum _
    have hF0 : 0 ≤ F := sum_nonneg fun s _ => i.p_nonneg s
    have hE0 : 0 ≤ E := sum_nonneg fun s _ => mul_nonneg (i.p_nonneg s) (Nat.cast_nonneg s)
    have hEr : E ≤ r * F := by
      rw [hE, hF, mul_sum]
      refine sum_le_sum fun s hs => ?_
      have : (s : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hs)
      nlinarith [i.p_nonneg s]
    have hvF : i.v * F ≤ W := le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s _ _ => i.p_nonneg s) i.v_nonneg) hwi
    -- (1) the policy
    have h1 : C * pval (.play i k) r ≤ F * (C * i.v + hid C τ + r * (G + W)) - (G + W) * E := by
      have : F * (C * i.v + hid C τ + r * (G + W)) - (G + W) * E
          = ∑ s ∈ range (r + 1), i.p s * (C * i.v + hid C τ + ((r : ℝ) - s) * (G + W)) := by
        rw [hF, hE, sum_mul, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
      rw [this]; simp only [pval]; rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hs)
      have h := hf2 s; rw [Nat.cast_sub hsr] at h
      have h' : hid C (f s) ≤ hid C τ := hmax s hs
      have : C * (i.v + pval (k s) (r - s)) ≤ C * i.v + hid C τ + ((r : ℝ) - s) * (G + W) := by linarith
      calc (C : ℝ) * (i.p s * (i.v + pval (k s) (r - s))) = i.p s * (C * (i.v + pval (k s) (r - s))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (i.p_nonneg s)
    -- (2) the fixed player with hidden capacity
    have h2 : F * (C * i.v + hid C τ) - (i.v + G) * E ≤ hid C (i :: τ) := by
      have e : F * (C * i.v + hid C τ) - (i.v + G) * E
          = ∑ s ∈ range (r + 1), i.p s * (((C : ℝ) - s) * i.v + (hid C τ - s * G)) := by
        rw [hF, hE, sum_mul, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
      rw [e, hid_cons]
      have ext : ∑ s ∈ range C, i.p s * ((C - s : ℕ) * i.v + ∑ y ∈ range (C - s), val τ y)
          = ∑ s ∈ range (C + 1), i.p s * ((C - s : ℕ) * i.v + ∑ y ∈ range (C - s), val τ y) := by
        rw [sum_range_succ]; simp
      rw [ext]
      refine le_trans (sum_le_sum fun s hs => ?_) (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        fun s _ _ => mul_nonneg (i.p_nonneg s) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) i.v_nonneg)
          (sum_nonneg fun y _ => val_nonneg τ y)))
      have hsC : s ≤ C := (Nat.lt_succ_iff.mp (mem_range.mp hs)).trans hr
      have := hid_shift C s τ G hτG hsC
      refine mul_le_mul_of_nonneg_left ?_ (i.p_nonneg s)
      rw [Nat.cast_sub hsC]; linarith
    -- (3) the difference
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h3 : (i.v - W) * E ≤ r * W * (1 - F) := by
      by_cases hv : i.v ≤ W
      · have : (i.v - W) * E ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hE0
        have : 0 ≤ r * W * (1 - F) := mul_nonneg (mul_nonneg hr0 hW) (by linarith)
        linarith
      · rw [not_le] at hv
        calc (i.v - W) * E ≤ (i.v - W) * (r * F) := mul_le_mul_of_nonneg_left hEr (by linarith)
          _ = r * (i.v * F) - r * W * F := by ring
          _ ≤ r * W - r * W * F := by nlinarith
          _ = _ := by ring
    have h4 : 0 ≤ r * G * (1 - F) := mul_nonneg (mul_nonneg hr0 hG0) (by linarith)
    nlinarith

/-- the hidden capacity is never better than the full one -/
lemma hid_le (C : ℕ) (l : List Item) (G : ℝ) (h : val l C ≤ G) : hid C l ≤ C * G := by
  calc hid C l ≤ ∑ _x ∈ range C, G := sum_le_sum fun x hx => (val_mono l (mem_range.mp hx).le).trans h
    _ = C * G := by simp

/-- adaptive value <= 2 G + W -/
theorem adapt_le (C : ℕ) (hC : 0 < C) (G W : ℝ) (hW : 0 ≤ W) (t : Policy)
    (hG : ∀ l, Path t l → ∀ l', l' <:+ l → val l' C ≤ G)
    (hw : ∀ l, Path t l → ∀ i ∈ l, i.v * ∑ s ∈ range (C + 1), i.p s ≤ W) :
    pval t C ≤ 2 * G + W := by
  obtain ⟨l, hl, h⟩ := hidden_capacity C G W hW t hG hw C le_rfl
  have h' := hid_le C l G (hG l hl l (List.suffix_refl _))
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  have : C * pval t C ≤ C * (2 * G + W) := by linarith
  exact le_of_mul_le_mul_left this hc

/-- if G is also at least the value of every single item of the tree: factor 3 -/
theorem adapt_le_three (C : ℕ) (hC : 0 < C) (G : ℝ) (t : Policy)
    (hG : ∀ l, Path t l → ∀ l', l'.Sublist l → val l' C ≤ G) : pval t C ≤ 3 * G := by
  have hG0 : 0 ≤ G := by simpa [val] using hG [] (Path.nil t) [] (List.Sublist.refl _)
  have := adapt_le C hC G G hG0 t (fun l hl l' h => hG l hl l' h.sublist) (fun l hl i hi => by
    have h := hG l hl [i] (List.singleton_sublist.mpr hi)
    simp only [val, add_zero] at h
    rw [mul_sum]; refine le_trans (le_of_eq (sum_congr rfl fun s _ => by ring)) h)
  linarith

end UpperBound
#print axioms UpperBound.adapt_le_three
