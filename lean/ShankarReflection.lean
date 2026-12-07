import Mathlib

/-!
# Prefix reflection for the descent-refined ballot count

The forced final element of the second set in the paper is removed. On
zero-based ground sets of sizes m and n, n ≤ m, a pair with sizes d+1,d
is good when its prefix counts never violate the ballot inequality
before the removed final element. Reflection at the first violation
bijects the bad pairs with pairs of sizes d,d+1.

This proves the subtraction of binomial products for these subset pairs;
the correspondence with runs of the original ballot words and the
subsequent convolution are completed by ShankarBallotEnds,
ShankarRunCoordinates, ShankarConvolution and ShankarBridge.
-/
namespace ShankarReflection
open Finset

def low (s : Finset ℕ) (t : ℕ) : Finset ℕ := s.filter (fun i => i < t)
def high (s : Finset ℕ) (t : ℕ) : Finset ℕ := s.filter (fun i => t ≤ i)
def pref (s : Finset ℕ) (t : ℕ) : ℕ := (low s t).card

@[simp] theorem pref_zero (s : Finset ℕ) : pref s 0 = 0 := by
  simp [pref, low]

theorem pref_le (s : Finset ℕ) (t : ℕ) : pref s t ≤ s.card :=
  card_le_card (filter_subset _ _)

theorem pref_full {s : Finset ℕ} {t : ℕ} (h : s ⊆ range t) : pref s t = s.card := by
  unfold pref low
  congr 1
  apply filter_eq_self.mpr
  intro i hi
  exact mem_range.mp (h hi)

theorem pref_succ (s : Finset ℕ) (t : ℕ) :
    pref s (t+1) = pref s t + if t ∈ s then 1 else 0 := by
  by_cases h : t ∈ s
  · have he : low s (t+1) = insert t (low s t) := by
      ext i
      simp only [low, mem_filter, mem_insert]
      constructor
      · rintro ⟨hi, hi'⟩
        by_cases hit : i = t
        · exact Or.inl hit
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (rfl | ⟨hi, hi'⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨hi, by omega⟩
    have hn : t ∉ low s t := by simp [low]
    simp only [pref, he, card_insert_of_not_mem hn, h, if_true]
  · have he : low s (t+1) = low s t := by
      ext i
      simp only [low, mem_filter]
      constructor
      · rintro ⟨hi, hi'⟩
        have hne : i ≠ t := fun e => h (e ▸ hi)
        exact ⟨hi, by omega⟩
      · rintro ⟨hi, hi'⟩
        exact ⟨hi, by omega⟩
    simp [pref, he, h]

def mix (t : ℕ) (a b : Finset ℕ) : Finset ℕ := high a t ∪ low b t

theorem mix_pref (t u : ℕ) (a b : Finset ℕ) (hu : u ≤ t) :
    pref (mix t a b) u = pref b u := by
  unfold pref
  congr 1
  ext i
  simp only [mix, high, low, mem_union, mem_filter]
  constructor
  · rintro ⟨⟨ha, ht⟩ | ⟨hb, ht⟩, hi⟩
    · omega
    · exact ⟨hb, hi⟩
  · rintro ⟨hb, hi⟩
    exact ⟨Or.inr ⟨hb, by omega⟩, hi⟩

theorem mix_subset {a b : Finset ℕ} {m t : ℕ}
    (ha : a ⊆ range m) (ht : t ≤ m) : mix t a b ⊆ range m := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact ha (mem_filter.mp h).1
  · exact mem_range.mpr (lt_of_lt_of_le (mem_filter.mp h).2 ht)

theorem mix_card (t : ℕ) (a b : Finset ℕ) :
    (mix t a b).card + pref a t = a.card + pref b t := by
  have hu : high a t ∪ low a t = a := by
    ext i
    simp only [high, low, mem_union, mem_filter]
    constructor
    · rintro (⟨hi,_⟩ | ⟨hi,_⟩) <;> exact hi
    · intro hi
      by_cases h : i < t
      · exact Or.inr ⟨hi,h⟩
      · exact Or.inl ⟨hi,by omega⟩
  have hd (s u : Finset ℕ) : Disjoint (high s t) (low u t) := by
    apply disjoint_left.mpr
    intro i hi hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    omega
  have hh := card_union_of_disjoint (hd a a)
  rw [hu] at hh
  unfold mix pref
  rw [card_union_of_disjoint (hd a b)]
  omega

theorem mix_twice (t : ℕ) (a b : Finset ℕ) :
    mix t (mix t a b) (mix t b a) = a := by
  ext i
  by_cases h : i < t
  · have hn : ¬ t ≤ i := by omega
    simp [mix, high, low, h, hn]
  · have hh : t ≤ i := by omega
    simp [mix, high, low, h, hh]

abbrev Pair := Finset ℕ × Finset ℕ

def flipAt (t : ℕ) (p : Pair) : Pair :=
  (mix t p.1 p.2, mix t p.2 p.1)

theorem flipAt_twice (t : ℕ) (p : Pair) : flipAt t (flipAt t p) = p := by
  apply Prod.ext
  · exact mix_twice t p.1 p.2
  · exact mix_twice t p.2 p.1

def Cross (a b : Finset ℕ) (t : ℕ) : Prop := pref b t < pref a t

instance (a b : Finset ℕ) (t : ℕ) : Decidable (Cross a b t) := by
  unfold Cross
  infer_instance

noncomputable def firstCross (a b : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ t, Cross a b t then Nat.find h else 0

theorem firstCross_spec {a b : Finset ℕ} (h : ∃ t, Cross a b t) :
    Cross a b (firstCross a b) ∧ ∀ u < firstCross a b, ¬ Cross a b u := by
  classical
  simp only [firstCross, dif_pos h]
  exact ⟨Nat.find_spec h, fun _ hu => Nat.find_min h hu⟩

theorem firstCross_eq {a b : Finset ℕ} {t : ℕ}
    (ht : Cross a b t) (hmin : ∀ u < t, ¬ Cross a b u) : firstCross a b = t := by
  classical
  have h : ∃ t, Cross a b t := ⟨t, ht⟩
  simp only [firstCross, dif_pos h]
  exact (Nat.find_eq_iff h).mpr ⟨ht,hmin⟩

theorem firstCross_le {a b : Finset ℕ} {t : ℕ} (h : Cross a b t) :
    firstCross a b ≤ t := by
  classical
  have hex : ∃ t, Cross a b t := ⟨t,h⟩
  simp only [firstCross, dif_pos hex]
  exact Nat.find_min' hex h

theorem firstCross_difference {a b : Finset ℕ} (h : ∃ t, Cross a b t) :
    pref a (firstCross a b) = pref b (firstCross a b) + 1 := by
  obtain ⟨hc,hm⟩ := firstCross_spec h
  generalize he : firstCross a b = t at hc hm ⊢
  cases t with
  | zero => simp [Cross] at hc
  | succ t =>
    have hn := hm t (by omega)
    unfold Cross at hc hn
    rw [pref_succ, pref_succ] at hc ⊢
    by_cases ha : t ∈ a <;> by_cases hb : t ∈ b <;>
      simp only [ha, hb, if_true, if_false] at hc ⊢ <;> omega

theorem firstCross_swapped {a b : Finset ℕ} (h : ∃ t, Cross a b t) :
    firstCross (mix (firstCross a b) b a) (mix (firstCross a b) a b) =
      firstCross a b := by
  obtain ⟨hc,hm⟩ := firstCross_spec h
  apply firstCross_eq
  · unfold Cross at hc ⊢
    rw [mix_pref _ _ _ _ le_rfl, mix_pref _ _ _ _ le_rfl]
    exact hc
  · intro u hu
    unfold Cross
    rw [mix_pref _ _ _ _ hu.le, mix_pref _ _ _ _ hu.le]
    exact hm u hu

noncomputable def reflect (p : Pair) : Pair := flipAt (firstCross p.1 p.2) p
noncomputable def unreflect (p : Pair) : Pair := flipAt (firstCross p.2 p.1) p

theorem unreflect_reflect (p : Pair) (h : ∃ t, Cross p.1 p.2 t) :
    unreflect (reflect p) = p := by
  unfold unreflect reflect
  change flipAt (firstCross (mix (firstCross p.1 p.2) p.2 p.1)
    (mix (firstCross p.1 p.2) p.1 p.2)) (flipAt (firstCross p.1 p.2) p) = p
  rw [firstCross_swapped h, flipAt_twice]

theorem reflect_unreflect (p : Pair) (h : ∃ t, Cross p.2 p.1 t) :
    reflect (unreflect p) = p := by
  unfold unreflect reflect
  change flipAt (firstCross (mix (firstCross p.2 p.1) p.1 p.2)
    (mix (firstCross p.2 p.1) p.2 p.1)) (flipAt (firstCross p.2 p.1) p) = p
  rw [firstCross_swapped h, flipAt_twice]

def allPairs (m n a b : ℕ) : Finset Pair :=
  ((range m).powersetCard a) ×ˢ ((range n).powersetCard b)

theorem mem_allPairs (m n a b : ℕ) (p : Pair) :
    p ∈ allPairs m n a b ↔
      (p.1 ⊆ range m ∧ p.1.card = a) ∧ (p.2 ⊆ range n ∧ p.2.card = b) := by
  unfold allPairs
  exact Finset.mem_product.trans (and_congr Finset.mem_powersetCard Finset.mem_powersetCard)

theorem allPairs_card (m n a b : ℕ) :
    (allPairs m n a b).card = m.choose a * n.choose b := by
  rw [allPairs, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_range, Finset.card_range]

def badPred (n : ℕ) (p : Pair) : Prop := ∃ t ≤ n, Cross p.1 p.2 t

noncomputable def badPairs (m n d : ℕ) : Finset Pair := by
  classical
  exact (allPairs m n (d+1) d).filter (badPred n)

noncomputable def goodPairs (m n d : ℕ) : Finset Pair := by
  classical
  exact (allPairs m n (d+1) d).filter (fun p => ¬ badPred n p)

theorem reflect_mem {m n d : ℕ} (hnm : n ≤ m) {p : Pair}
    (hp : p ∈ badPairs m n d) : reflect p ∈ allPairs m n d (d+1) := by
  classical
  have h := mem_filter.mp hp
  obtain ⟨⟨ha,hac⟩,⟨hb,hbc⟩⟩ := (mem_allPairs _ _ _ _ _).mp h.1
  obtain ⟨u,hu,hcross⟩ := h.2
  let t := firstCross p.1 p.2
  have ht : t ≤ n := (firstCross_le hcross).trans hu
  have hdiff : pref p.1 t = pref p.2 t + 1 := firstCross_difference ⟨u,hcross⟩
  have hca := mix_card t p.1 p.2
  have hcb := mix_card t p.2 p.1
  apply (mem_allPairs _ _ _ _ _).mpr
  change (mix t p.1 p.2 ⊆ range m ∧ (mix t p.1 p.2).card = d) ∧
    (mix t p.2 p.1 ⊆ range n ∧ (mix t p.2 p.1).card = d+1)
  exact ⟨⟨mix_subset ha (ht.trans hnm), by omega⟩,
    ⟨mix_subset hb ht, by omega⟩⟩

theorem target_cross {m n d : ℕ} {p : Pair} (hp : p ∈ allPairs m n d (d+1)) :
    Cross p.2 p.1 n := by
  obtain ⟨⟨_,ha⟩,⟨hb,hbc⟩⟩ := (mem_allPairs _ _ _ _ _).mp hp
  unfold Cross
  rw [pref_full hb, hbc]
  have h := pref_le p.1 n
  omega

theorem unreflect_mem {m n d : ℕ} (hnm : n ≤ m) {p : Pair}
    (hp : p ∈ allPairs m n d (d+1)) : unreflect p ∈ badPairs m n d := by
  classical
  obtain ⟨⟨ha,hac⟩,⟨hb,hbc⟩⟩ := (mem_allPairs _ _ _ _ _).mp hp
  have hc := target_cross hp
  let t := firstCross p.2 p.1
  have ht : t ≤ n := firstCross_le hc
  have hdiff : pref p.2 t = pref p.1 t + 1 := firstCross_difference ⟨n,hc⟩
  have hca := mix_card t p.1 p.2
  have hcb := mix_card t p.2 p.1
  apply mem_filter.mpr
  constructor
  · apply (mem_allPairs _ _ _ _ _).mpr
    change (mix t p.1 p.2 ⊆ range m ∧ (mix t p.1 p.2).card = d+1) ∧
      (mix t p.2 p.1 ⊆ range n ∧ (mix t p.2 p.1).card = d)
    exact ⟨⟨mix_subset ha (ht.trans hnm), by omega⟩,⟨mix_subset hb ht, by omega⟩⟩
  · refine ⟨t, ht, ?_⟩
    change pref (mix t p.2 p.1) t < pref (mix t p.1 p.2) t
    rw [mix_pref _ _ _ _ le_rfl, mix_pref _ _ _ _ le_rfl]
    omega

theorem badPairs_card (m n d : ℕ) (hnm : n ≤ m) :
    (badPairs m n d).card = m.choose d * n.choose (d+1) := by
  classical
  rw [← allPairs_card m n d (d+1)]
  apply Finset.card_nbij' reflect unreflect
  · exact fun _ hp => reflect_mem hnm hp
  · exact fun _ hp => unreflect_mem hnm hp
  · intro p hp
    obtain ⟨u,_,hu⟩ := (mem_filter.mp hp).2
    exact unreflect_reflect p ⟨u,hu⟩
  · intro p hp
    exact reflect_unreflect p ⟨n,target_cross hp⟩

-- The paper's binomial-difference formula for prefix-constrained subset pairs.
theorem goodPairs_card (m n d : ℕ) (hnm : n ≤ m) :
    (goodPairs m n d).card + m.choose d * n.choose (d+1) =
      m.choose (d+1) * n.choose d := by
  classical
  have hd : Disjoint (badPairs m n d) (goodPairs m n d) :=
    disjoint_filter_filter_neg _ _ _
  have hu : badPairs m n d ∪ goodPairs m n d = allPairs m n (d+1) d :=
    filter_union_filter_neg_eq _ _
  have h := card_union_of_disjoint hd
  rw [hu, allPairs_card, badPairs_card m n d hnm] at h
  omega

#print axioms ShankarReflection.firstCross_difference
#print axioms ShankarReflection.badPairs_card
#print axioms ShankarReflection.goodPairs_card

end ShankarReflection
