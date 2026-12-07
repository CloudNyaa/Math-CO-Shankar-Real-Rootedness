import ShankarReflection

/-!
# The forced endpoint and ordered run-coordinate form of the reflection count

This module connects the prefix-constrained subset pair count to the
ordered cumulative endpoint inequalities of the ballot-word argument.
Coordinates are zero-based, so the last B endpoint n represents r=n+1.
The correspondence with actual words is established in ShankarRunCoordinates
and connected to the original word polynomial in ShankarBridge.
-/
namespace ShankarBallotEnds
open Finset ShankarReflection

theorem pref_mono (s : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    pref s a ≤ pref s b := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm, ht.trans_le hab⟩

theorem pref_image (d : ℕ) (f : Fin d → ℕ) (hf : Function.Injective f) (t : ℕ) :
    pref (Finset.univ.image f) t = (Finset.univ.filter fun i => f i < t).card := by
  have he : low (Finset.univ.image f) t =
      (Finset.univ.filter fun i => f i < t).image f := by
    ext a
    simp only [low, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,rfl⟩,ht⟩
      exact ⟨i,ht,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
  unfold pref
  rw [he, Finset.card_image_of_injective _ hf]

theorem ordered_iff_prefix (d : ℕ) (a b : Fin d → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) :
    (∀ i, b i ≤ a i) ↔
      ∀ t, pref (Finset.univ.image a) t ≤ pref (Finset.univ.image b) t := by
  constructor
  · intro h t
    rw [pref_image d a ha.injective, pref_image d b hb.injective]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h i).trans_lt (Finset.mem_filter.mp hi).2⟩
  · intro h i
    by_contra! hi
    have he := h (b i)
    rw [pref_image d a ha.injective, pref_image d b hb.injective] at he
    let A := Finset.univ.filter (fun j : Fin d => a j < b i)
    let B := Finset.univ.filter (fun j : Fin d => b j < b i)
    have hsub : B ⊆ A := by
      intro j hj
      have hj' : j < i := hb.lt_iff_lt.mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha hj').trans hi⟩
    have hei : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hni : i ∉ B := by simp [B]
    have hcard : A.card ≤ B.card := he
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    exact hni (heq.symm ▸ hei)

theorem insert_endpoint_pref (B : Finset ℕ) (n t : ℕ) (ht : t ≤ n) :
    pref (insert n B) t = pref B t := by
  unfold pref
  congr 1
  ext i
  simp only [low, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h,hi⟩
    · omega
    · exact ⟨h,hi⟩
  · rintro ⟨h,hi⟩
    exact ⟨Or.inr h,hi⟩

def withEndpoint (n : ℕ) (p : Pair) : Pair := (p.1, insert n p.2)
def withoutEndpoint (n : ℕ) (p : Pair) : Pair := (p.1, p.2.erase n)

noncomputable def endpointPairs (m n d : ℕ) : Finset Pair := by
  classical
  exact (allPairs m (n+1) (d+1) (d+1)).filter
    (fun p => n ∈ p.2 ∧ ∀ t, pref p.1 t ≤ pref p.2 t)

theorem endpoint_mem {m n d : ℕ} {p : Pair} (hp : p ∈ goodPairs m n d) :
    withEndpoint n p ∈ endpointPairs m n d := by
  classical
  have h := Finset.mem_filter.mp hp
  obtain ⟨⟨ha,hac⟩,⟨hb,hbc⟩⟩ := (mem_allPairs _ _ _ _ _).mp h.1
  have hn : n ∉ p.2 := by
    intro hm
    have := Finset.mem_range.mp (hb hm)
    omega
  have hcard : (insert n p.2).card = d+1 := by
    rw [Finset.card_insert_of_not_mem hn,hbc]
  apply Finset.mem_filter.mpr
  constructor
  · apply (mem_allPairs _ _ _ _ _).mpr
    refine ⟨⟨ha,hac⟩,⟨?_,hcard⟩⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (Nat.lt.step (Finset.mem_range.mp (hb hi)))
  · refine ⟨Finset.mem_insert_self _ _,?_⟩
    intro t
    change pref p.1 t ≤ pref (insert n p.2) t
    by_cases ht : t ≤ n
    · rw [insert_endpoint_pref _ _ _ ht]
      exact Nat.le_of_not_gt (fun hc => h.2 ⟨t,ht,hc⟩)
    · have hfull : (insert n p.2) ⊆ Finset.range t := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Finset.mem_range.mpr (by omega)
        · have hi' := Finset.mem_range.mp (hb hi)
          exact Finset.mem_range.mpr (by omega)
      rw [pref_full hfull,hcard,← hac]
      exact pref_le p.1 t

theorem endpoint_erase_mem {m n d : ℕ} {p : Pair}
    (hp : p ∈ endpointPairs m n d) : withoutEndpoint n p ∈ goodPairs m n d := by
  classical
  have h := Finset.mem_filter.mp hp
  obtain ⟨⟨ha,hac⟩,⟨hb,hbc⟩⟩ := (mem_allPairs _ _ _ _ _).mp h.1
  have hn := h.2.1
  have hcard : (p.2.erase n).card = d := by
    rw [Finset.card_erase_of_mem hn,hbc]
    omega
  apply Finset.mem_filter.mpr
  constructor
  · apply (mem_allPairs _ _ _ _ _).mpr
    refine ⟨⟨ha,hac⟩,⟨?_,hcard⟩⟩
    intro i hi
    obtain ⟨hin,hi⟩ := Finset.mem_erase.mp hi
    have hi' := Finset.mem_range.mp (hb hi)
    exact Finset.mem_range.mpr (by omega)
  · rintro ⟨t,ht,hcross⟩
    have he : pref (p.2.erase n) t = pref p.2 t := by
      have hinsert := insert_endpoint_pref (p.2.erase n) n t ht
      rw [Finset.insert_erase hn] at hinsert
      exact hinsert.symm
    change pref (p.2.erase n) t < pref p.1 t at hcross
    rw [he] at hcross
    exact (not_lt_of_ge (h.2.2 t)) hcross

theorem endpointPairs_card (m n d : ℕ) (hnm : n ≤ m) :
    (endpointPairs m n d).card + m.choose d * n.choose (d+1) =
      m.choose (d+1) * n.choose d := by
  classical
  have he : (goodPairs m n d).card = (endpointPairs m n d).card := by
    apply Finset.card_nbij' (withEndpoint n) (withoutEndpoint n)
    · exact fun _ hp => endpoint_mem hp
    · exact fun _ hp => endpoint_erase_mem hp
    · intro p hp
      have h := (mem_allPairs _ _ _ _ _).mp (Finset.mem_filter.mp hp).1
      have hn : n ∉ p.2 := by
        intro hi
        have := Finset.mem_range.mp (h.2.1 hi)
        omega
      apply Prod.ext
      · rfl
      · exact Finset.erase_insert hn
    · intro p hp
      have hn := (Finset.mem_filter.mp hp).2.1
      apply Prod.ext
      · rfl
      · exact Finset.insert_erase hn
  rw [← he]
  exact goodPairs_card m n d hnm

theorem endpointPairs_ordered {m n d : ℕ} {p : Pair}
    (hp : p ∈ endpointPairs m n d) :
    ∃ a b : Fin (d+1) → ℕ, StrictMono a ∧ StrictMono b ∧
      Finset.univ.image a = p.1 ∧ Finset.univ.image b = p.2 ∧
      (∀ i, a i < m ∧ b i ≤ n ∧ b i ≤ a i) ∧ b (Fin.last d) = n := by
  classical
  have h := Finset.mem_filter.mp hp
  obtain ⟨⟨ha,hac⟩,⟨hb,hbc⟩⟩ := (mem_allPairs _ _ _ _ _).mp h.1
  let a := p.1.orderEmbOfFin hac
  let b := p.2.orderEmbOfFin hbc
  have hea : Finset.univ.image a = p.1 := Finset.image_orderEmbOfFin_univ _ _
  have heb : Finset.univ.image b = p.2 := Finset.image_orderEmbOfFin_univ _ _
  have hpref : ∀ t, pref (Finset.univ.image a) t ≤ pref (Finset.univ.image b) t := by
    rw [hea,heb]
    exact h.2.2
  have hord := (ordered_iff_prefix (d+1) a b a.strictMono b.strictMono).mpr hpref
  have hmem (i : Fin (d+1)) : b i ∈ p.2 := Finset.orderEmbOfFin_mem _ _ _
  refine ⟨a,b,a.strictMono,b.strictMono,hea,heb,?_,?_⟩
  · intro i
    exact ⟨Finset.mem_range.mp (ha (Finset.orderEmbOfFin_mem _ _ _)),
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (hb (hmem i))),hord i⟩
  · have hlast : b (Fin.last d) ≤ n :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (hb (hmem _)))
    have hn : n ∈ Finset.univ.image b := heb.symm ▸ h.2.1
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hn
    apply le_antisymm hlast
    rw [← hi]
    exact b.monotone (Fin.le_last _)

#print axioms ShankarBallotEnds.ordered_iff_prefix
#print axioms ShankarBallotEnds.endpointPairs_card
#print axioms ShankarBallotEnds.endpointPairs_ordered

end ShankarBallotEnds
