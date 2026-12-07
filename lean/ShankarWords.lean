import Mathlib

/-!
# Shankar Conjecture 9.1: statement and finite combinatorial checks

This module distinguishes the original finite-function word definition from
a prefix-pruned list enumerator. The all-k equality between the enumerator
and the original word polynomial, the coefficient formula, and the
all-k real-rootedness theorem remain separate proof obligations.
-/

namespace Shankar
open Polynomial

abbrev Letter := Fin 3

-- The letters 0,1,2 stand for the paper's 1,2,3.
def prefixCount {n : ℕ} (w : Fin n → Letter) (t : ℕ) (l : Letter) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i.val < t ∧ w i = l).card

def sourceValid (k : ℕ) (w : Fin (3*k) → Letter) : Prop :=
  (∀ l : Letter, prefixCount w (3*k) l = k) ∧
  (∀ t : Fin (3*k+1), prefixCount w t.val 1 ≤ prefixCount w t.val 0 ∧
    prefixCount w t.val 2 ≤ prefixCount w t.val 1) ∧
  (∀ i j : Fin (3*k), i < j → ¬ (w i = 2 ∧ w j = 0))

noncomputable def sourceWords (k : ℕ) : Finset (Fin (3*k) → Letter) := by
  classical
  exact Finset.univ.filter (sourceValid k)

noncomputable def sourceDesc {n : ℕ} (w : Fin n → Letter) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin n, j.val = i.val + 1 ∧ w j < w i).card

noncomputable def sourcePolynomial (k : ℕ) : ℝ[X] :=
  (sourceWords k).sum fun w => X ^ sourceDesc w

def RealRooted (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0

-- This is a statement, NOT a theorem proved by this file.
def OriginalConjecture : Prop :=
  ∀ k : ℕ, 0 < k → RealRooted (sourcePolynomial k)

/-! A computational enumerator, with an exact recursive membership lemma. -/

def stepOK (k a b c : ℕ) (l : Letter) : Prop :=
  if l = 0 then a < k ∧ c = 0
  else if l = 1 then b < a
  else a = k ∧ c < b

instance (k a b c : ℕ) (l : Letter) : Decidable (stepOK k a b c l) := by
  unfold stepOK
  infer_instance

def nextA (a : ℕ) (l : Letter) := a + if l = 0 then 1 else 0
def nextB (b : ℕ) (l : Letter) := b + if l = 1 then 1 else 0
def nextC (c : ℕ) (l : Letter) := c + if l = 2 then 1 else 0

def legalFrom (k : ℕ) : List Letter → ℕ → ℕ → ℕ → Prop
  | [], a, b, c => a = k ∧ b = k ∧ c = k
  | l :: w, a, b, c =>
    stepOK k a b c l ∧ legalFrom k w (nextA a l) (nextB b l) (nextC c l)

def enumerate (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Finset (List Letter)
  | 0, a, b, c => if a = k ∧ b = k ∧ c = k then {[]} else ∅
  | n+1, a, b, c =>
    Finset.univ.biUnion fun l : Letter =>
      if stepOK k a b c l then
        (enumerate k n (nextA a l) (nextB b l) (nextC c l)).image (List.cons l)
      else ∅

theorem mem_enumerate_succ (k n a b c : ℕ) (w : List Letter) :
    w ∈ enumerate k (n+1) a b c ↔
      ∃ l : Letter, ∃ v : List Letter, stepOK k a b c l ∧
        v ∈ enumerate k n (nextA a l) (nextB b l) (nextC c l) ∧ l :: v = w := by
  simp only [enumerate, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩
    by_cases h : stepOK k a b c l
    · rw [if_pos h] at hl
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hl
      exact ⟨l, v, h, hv, he⟩
    · simp [h] at hl
  · rintro ⟨l, v, h, hv, he⟩
    refine ⟨l, ?_⟩
    rw [if_pos h]
    exact Finset.mem_image.mpr ⟨v, hv, he⟩

theorem mem_enumerate (k n a b c : ℕ) (w : List Letter) :
    w ∈ enumerate k n a b c ↔ w.length = n ∧ legalFrom k w a b c := by
  induction n generalizing a b c w with
  | zero =>
    cases w <;> by_cases h : a = k ∧ b = k ∧ c = k <;>
      simp [enumerate, legalFrom, h]
  | succ n ih =>
    rw [mem_enumerate_succ]
    cases w with
    | nil => simp
    | cons l w =>
      constructor
      · rintro ⟨q, v, hq, hv, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [ih] at hv
        exact ⟨by simpa using hv.1, hq, hv.2⟩
      · rintro ⟨hlen, hvalid⟩
        change stepOK k a b c l ∧
          legalFrom k w (nextA a l) (nextB b l) (nextC c l) at hvalid
        refine ⟨l, w, hvalid.1, ?_, rfl⟩
        rw [ih]
        exact ⟨by simpa using hlen, hvalid.2⟩

def words (k : ℕ) : Finset (List Letter) := enumerate k (3*k) 0 0 0

def desc (w : List Letter) : ℕ :=
  ((w.zip w.tail).filter fun ab => decide (ab.2 < ab.1)).length

def descCount (k d : ℕ) : ℕ := ((words k).filter fun w => desc w = d).card

def smallTable : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1,2,1]
  | 3 => [1,6,10,4]
  | 4 => [1,12,43,50,15]
  | 5 => [1,20,125,288,238,56]
  | _ => []

-- Finite enumerator check; no claim of an all-k formula.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem smallTables :
    ∀ k : Fin 6, ∀ d : Fin 16, 0 < k.val →
      descCount k.val d.val = ((smallTable k.val)[d.val]?).getD 0 := by
  native_decide

#print Shankar.OriginalConjecture
#print axioms Shankar.mem_enumerate
#print axioms Shankar.smallTables

/-! The recursive enumerator corresponds to the actual prefix-count definition. -/

def StateOK (k a b c : ℕ) : Prop :=
  c ≤ b ∧ b ≤ a ∧ a ≤ k ∧ (0 < c → a = k)

theorem stepOK_iff_next_state (k a b c : ℕ) (l : Letter)
    (h : StateOK k a b c) :
    stepOK k a b c l ↔ StateOK k (nextA a l) (nextB b l) (nextC c l) := by
  fin_cases l <;>
    simp [stepOK, nextA, nextB, nextC, StateOK] at h ⊢ <;> omega

@[simp] theorem prefixCount_zero {n : ℕ} (w : Fin n → Letter) (l : Letter) :
    prefixCount w 0 l = 0 := by
  simp [prefixCount]

theorem prefixCount_mono {n : ℕ} (w : Fin n → Letter) (l : Letter)
    {s t : ℕ} (hst : s ≤ t) : prefixCount w s l ≤ prefixCount w t l := by
  apply Finset.card_le_card
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le h.1 hst, h.2⟩

theorem prefixCount_pos {n : ℕ} (w : Fin n → Letter) (t : ℕ) (l : Letter) :
    0 < prefixCount w t l ↔ ∃ i : Fin n, i.val < t ∧ w i = l := by
  unfold prefixCount
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

theorem prefixCount_succ_head {n : ℕ} (w : Fin (n+1) → Letter) (t : ℕ) (l : Letter) :
    prefixCount w (t+1) l =
      (if w 0 = l then 1 else 0) + prefixCount (fun i : Fin n => w i.succ) t l := by
  simp only [prefixCount, Finset.card_filter, Fin.sum_univ_succ, Fin.val_zero,
    Nat.zero_lt_succ, true_and, Fin.val_succ, Nat.succ_lt_succ_iff]

def PrefixState {n : ℕ} (k : ℕ) (w : Fin n → Letter) (a b c t : ℕ) : Prop :=
  StateOK k (a + prefixCount w t 0) (b + prefixCount w t 1) (c + prefixCount w t 2)

def EndState {n : ℕ} (k : ℕ) (w : Fin n → Letter) (a b c : ℕ) : Prop :=
  a + prefixCount w n 0 = k ∧ b + prefixCount w n 1 = k ∧
    c + prefixCount w n 2 = k

theorem prefixState_succ_head {n : ℕ} (k : ℕ) (w : Fin (n+1) → Letter)
    (a b c t : ℕ) :
    PrefixState k w a b c (t+1) ↔
      PrefixState k (fun i : Fin n => w i.succ)
        (nextA a (w 0)) (nextB b (w 0)) (nextC c (w 0)) t := by
  simp only [PrefixState, prefixCount_succ_head, nextA, nextB, nextC, Nat.add_assoc]

theorem endState_succ_head {n : ℕ} (k : ℕ) (w : Fin (n+1) → Letter) (a b c : ℕ) :
    EndState k w a b c ↔ EndState k (fun i : Fin n => w i.succ)
      (nextA a (w 0)) (nextB b (w 0)) (nextC c (w 0)) := by
  simp only [EndState, prefixCount_succ_head, nextA, nextB, nextC, Nat.add_assoc]

theorem legalFrom_ofFn_iff {n : ℕ} (k : ℕ) (w : Fin n → Letter) (a b c : ℕ)
    (h : StateOK k a b c) :
    legalFrom k (List.ofFn w) a b c ↔
      EndState k w a b c ∧ ∀ t : ℕ, t ≤ n → PrefixState k w a b c t := by
  induction n generalizing a b c with
  | zero =>
    simp [List.ofFn_zero, legalFrom, EndState, PrefixState, prefixCount, h]
  | succ n ih =>
    rw [List.ofFn_succ, legalFrom]
    constructor
    · rintro ⟨hs, hl⟩
      have hn := (stepOK_iff_next_state k a b c (w 0) h).mp hs
      obtain ⟨he, hp⟩ := (ih _ _ _ _ hn).mp hl
      refine ⟨(endState_succ_head k w a b c).mpr he, ?_⟩
      intro t ht
      cases t with
      | zero => simpa [PrefixState] using h
      | succ t =>
        exact (prefixState_succ_head k w a b c t).mpr (hp t (by omega))
    · rintro ⟨he, hp⟩
      have h1 := (prefixState_succ_head k w a b c 0).mp (hp 1 (by omega))
      have hn : StateOK k (nextA a (w 0)) (nextB b (w 0)) (nextC c (w 0)) := by
        simpa [PrefixState] using h1
      refine ⟨(stepOK_iff_next_state k a b c (w 0) h).mpr hn,
        (ih _ _ _ _ hn).mpr ⟨(endState_succ_head k w a b c).mp he, ?_⟩⟩
      intro t ht
      exact (prefixState_succ_head k w a b c t).mp (hp (t+1) (by omega))

theorem sourceValid_iff_prefixState (k : ℕ) (w : Fin (3*k) → Letter) :
    sourceValid k w ↔
      EndState k w 0 0 0 ∧ ∀ t : ℕ, t ≤ 3*k → PrefixState k w 0 0 0 t := by
  classical
  constructor
  · rintro ⟨hcount, hprefix, horder⟩
    refine ⟨by simpa [EndState] using And.intro (hcount 0) (And.intro (hcount 1) (hcount 2)), ?_⟩
    intro t ht
    have hp := hprefix ⟨t, by omega⟩
    change prefixCount w t 1 ≤ prefixCount w t 0 ∧
      prefixCount w t 2 ≤ prefixCount w t 1 at hp
    have ha : prefixCount w t 0 ≤ k := by
      calc
        prefixCount w t 0 ≤ prefixCount w (3*k) 0 := prefixCount_mono w 0 ht
        _ = k := hcount 0
    simp only [PrefixState, StateOK, zero_add]
    refine ⟨hp.2, hp.1, ha, ?_⟩
    intro hc
    obtain ⟨i, hi, hi2⟩ := (prefixCount_pos w t 2).mp hc
    have heq : (Finset.univ.filter fun j : Fin (3*k) => j.val < t ∧ w j = 0) =
        Finset.univ.filter (fun j : Fin (3*k) => j.val < 3*k ∧ w j = 0) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hj⟩
        exact ⟨j.isLt, hj⟩
      · rintro ⟨_, hj⟩
        refine ⟨?_, hj⟩
        by_contra! hn
        have hij : i < j := by
          change i.val < j.val
          omega
        exact horder i j hij ⟨hi2, hj⟩
    unfold prefixCount
    rw [heq]
    exact hcount 0
  · rintro ⟨he, hp⟩
    have hc : prefixCount w (3*k) 0 = k ∧ prefixCount w (3*k) 1 = k ∧
        prefixCount w (3*k) 2 = k := by simpa [EndState] using he
    refine ⟨?_, ?_, ?_⟩
    · intro l
      fin_cases l
      · exact hc.1
      · exact hc.2.1
      · exact hc.2.2
    · intro t
      have h := hp t.val (by have := t.isLt; omega)
      simp only [PrefixState, StateOK, zero_add] at h
      exact ⟨h.2.1, h.1⟩
    · intro i j hij hpair
      have hi : 0 < prefixCount w (i.val+1) 2 :=
        (prefixCount_pos w (i.val+1) 2).mpr ⟨i, by omega, hpair.1⟩
      have h := hp (i.val+1) (by have := i.isLt; omega)
      simp only [PrefixState, StateOK, zero_add] at h
      have hk := h.2.2.2 hi
      let s := Finset.univ.filter (fun u : Fin (3*k) => u.val < i.val+1 ∧ w u = 0)
      let t := Finset.univ.filter (fun u : Fin (3*k) => u.val < 3*k ∧ w u = 0)
      have hsub : s ⊆ t := by
        intro u hu
        have hu' := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt, hu'.2⟩
      have hcard : t.card ≤ s.card := by
        change prefixCount w (3*k) 0 ≤ prefixCount w (i.val+1) 0
        rw [hc.1, hk]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hj : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, hpair.2⟩
      rw [← heq] at hj
      have hj' := (Finset.mem_filter.mp hj).2.1
      change i.val < j.val at hij
      omega

theorem mem_words_ofFn_iff (k : ℕ) (w : Fin (3*k) → Letter) :
    List.ofFn w ∈ words k ↔ sourceValid k w := by
  rw [words, mem_enumerate, List.length_ofFn]
  simp only [eq_self, true_and]
  rw [legalFrom_ofFn_iff k w 0 0 0 (by simp [StateOK]), sourceValid_iff_prefixState]

#print axioms Shankar.legalFrom_ofFn_iff
#print axioms Shankar.sourceValid_iff_prefixState
#print axioms Shankar.mem_words_ofFn_iff

/-! The descent statistic and the complete generating polynomial are
preserved by the finite-function to list correspondence. -/

private theorem sourceDesc_succ {n : ℕ} (w : Fin (n+2) → Letter) :
    sourceDesc w = (if w 1 < w 0 then 1 else 0) +
      sourceDesc (fun i : Fin (n+1) => w i.succ) := by
  classical
  have hhead : (∃ j : Fin (n+2), j.val = (0 : Fin (n+2)).val + 1 ∧
      w j < w 0) ↔ w 1 < w 0 := by
    constructor
    · rintro ⟨j,hj,hh⟩
      have he : j = 1 := Fin.ext (by simpa using hj)
      simpa [he] using hh
    · intro h
      exact ⟨1, rfl, h⟩
  have htail (i : Fin (n+1)) :
      (∃ j : Fin (n+2), j.val = i.succ.val + 1 ∧ w j < w i.succ) ↔
      (∃ j : Fin (n+1), j.val = i.val + 1 ∧ w j.succ < w i.succ) := by
    constructor
    · rintro ⟨j,hj,hh⟩
      have hval : j.val = i.val + 2 := by simpa only [Fin.val_succ, Nat.add_assoc] using hj
      let q : Fin (n+1) := ⟨j.val-1, by have := j.isLt; omega⟩
      have hq : q.succ = j := Fin.ext (by dsimp [q]; omega)
      exact ⟨q, by dsimp [q]; omega, by simpa [hq] using hh⟩
    · rintro ⟨j,hj,hh⟩
      exact ⟨j.succ, by simp only [Fin.val_succ]; omega, hh⟩
  simp only [sourceDesc, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp only [hhead, htail]

theorem desc_ofFn (n : ℕ) (w : Fin n → Letter) :
    desc (List.ofFn w) = sourceDesc w := by
  induction n with
  | zero => simp [desc, sourceDesc]
  | succ n ih =>
    cases n with
    | zero =>
      have hz : sourceDesc w = 0 := by
        classical
        unfold sourceDesc
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro i _
        rintro ⟨j,hj,_⟩
        have hi := i.isLt
        have hj' := j.isLt
        omega
      rw [hz]
      simp [List.ofFn_succ, desc]
    | succ n =>
      rw [sourceDesc_succ, ← ih (fun i : Fin (n+1) => w i.succ)]
      rw [List.ofFn_succ]
      have he : List.ofFn (fun i : Fin (n+1) => w i.succ) =
          w 1 :: List.ofFn (fun i : Fin n => w i.succ.succ) := by
        rw [List.ofFn_succ]
        rfl
      rw [he]
      by_cases h : w 1 < w 0 <;> simp [desc, h, Nat.add_comm]

theorem sourceWords_image (k : ℕ) :
    (sourceWords k).image List.ofFn = words k := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    have hv' : sourceValid k v := (Finset.mem_filter.mp hv).2
    exact (mem_words_ofFn_iff k v).mpr hv'
  · intro h
    have hl : w.length = 3*k := (mem_enumerate k (3*k) 0 0 0 w).mp h |>.1
    let v : Fin (3*k) → Letter := fun i => w.get (Fin.cast hl.symm i)
    have hv : List.ofFn v = w := by
      unfold v
      rw [← List.ofFn_congr hl w.get, List.ofFn_get]
    have hvalid : sourceValid k v := (mem_words_ofFn_iff k v).mp (hv.symm ▸ h)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvalid⟩, hv⟩

noncomputable def enumeratedPolynomial (k : ℕ) : ℝ[X] :=
  (words k).sum fun w => X ^ desc w

theorem sourcePolynomial_eq_enumerated (k : ℕ) :
    sourcePolynomial k = enumeratedPolynomial k := by
  classical
  unfold sourcePolynomial enumeratedPolynomial
  rw [← sourceWords_image k, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro w _
    rw [desc_ofFn]
  · exact List.ofFn_injective.injOn

#print axioms Shankar.desc_ofFn
#print axioms Shankar.sourcePolynomial_eq_enumerated

end Shankar
