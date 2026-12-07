import ShankarWords

/-!
# Word-to-gap encoding

The letter 1 (the paper's letter 2) is removed to form a skeleton.
Each gap is recorded as the number of removed letters preceding the
next skeleton letter; a final number records any trailing middle
letters. This encoding is reversible, and the original legal words
have skeleton 0^k 2^k.

The endpoint-statistic bijection and full word decomposition into the
ballot-count factors are completed in ShankarHalves,
ShankarRunCoordinates and ShankarBridge.
-/
namespace ShankarGaps
open Shankar

abbrev GapCode := List (ℕ × Letter) × ℕ

def incGap : GapCode → GapCode
  | ([],n) => ([],n+1)
  | ((n,l)::xs,t) => ((n+1,l)::xs,t)

def encode : List Letter → GapCode
  | [] => ([],0)
  | l::w =>
    if l=1 then incGap (encode w)
    else ((0,l)::(encode w).1,(encode w).2)

def decodeBlocks : List (ℕ × Letter) → List Letter
  | [] => []
  | (n,l)::xs => List.replicate n 1 ++ l :: decodeBlocks xs

def decode (g : GapCode) : List Letter :=
  decodeBlocks g.1 ++ List.replicate g.2 1

theorem decode_incGap (g : GapCode) : decode (incGap g) = (1:Letter)::decode g := by
  rcases g with ⟨xs,t⟩
  cases xs with
  | nil => simp [decode,incGap,decodeBlocks,List.replicate_succ]
  | cons x xs =>
    rcases x with ⟨n,l⟩
    simp [decode,incGap,decodeBlocks,List.replicate_succ,List.append_assoc]

theorem decode_encode (w : List Letter) : decode (encode w) = w := by
  induction w with
  | nil => simp [encode,decode,decodeBlocks]
  | cons l w ih =>
    by_cases hl : l=1
    · subst l
      rw [encode,if_pos rfl,decode_incGap,ih]
    · rw [encode,if_neg hl]
      change l :: decode (encode w) = l::w
      rw [ih]

theorem encode_replicate (n : ℕ) : encode (List.replicate n (1:Letter)) = ([],n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,encode,if_pos rfl,ih]
    rfl

theorem encode_block (n : ℕ) (l : Letter) (w : List Letter) (hl : l≠1) :
    encode (List.replicate n 1 ++ l::w) = ((n,l)::(encode w).1,(encode w).2) := by
  induction n with
  | zero => simp [encode,hl]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,encode,if_pos rfl,ih]
    rfl

theorem encode_decode (g : GapCode) (h : ∀ p ∈ g.1, p.2 ≠ 1) :
    encode (decode g) = g := by
  rcases g with ⟨xs,t⟩
  induction xs with
  | nil => exact encode_replicate t
  | cons p xs ih =>
    rcases p with ⟨n,l⟩
    have hl : l≠1 := h (n,l) List.mem_cons_self
    have hh : ∀ p ∈ xs, p.2 ≠ 1 := fun p hp => h p (List.mem_cons_of_mem _ hp)
    change encode ((List.replicate n 1 ++ l::decodeBlocks xs) ++ List.replicate t 1) =
      ((n,l)::xs,t)
    rw [List.append_assoc,List.cons_append,encode_block _ _ _ hl]
    have he : encode (decodeBlocks xs ++ List.replicate t 1) = (xs,t) := ih hh
    rw [he]

theorem encode_nonmiddle (w : List Letter) : ∀ p ∈ (encode w).1, p.2 ≠ 1 := by
  induction w with
  | nil => simp [encode]
  | cons l w ih =>
    rw [encode]
    by_cases hl : l=1
    · rw [if_pos hl]
      rcases he : encode w with ⟨xs,t⟩
      rw [he] at ih
      cases xs with
      | nil => simp [incGap]
      | cons x xs =>
        rcases x with ⟨n,a⟩
        simp only [incGap,List.mem_cons,Prod.mk.injEq,Prod.fst,Prod.snd] at ih ⊢
        intro p hp
        rcases hp with rfl | hp
        · exact ih (n,a) (Or.inl rfl)
        · exact ih p (Or.inr hp)
    · rw [if_neg hl]
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hl
      · exact ih p hp

theorem skeleton_encode (w : List Letter) :
    (encode w).1.map Prod.snd = w.filter (fun l => decide (l≠1)) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    by_cases hl : l=1
    · subst l
      rw [encode,if_pos rfl]
      simp only [List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
      rw [← ih]
      rcases he : encode w with ⟨xs,t⟩
      cases xs with
      | nil => rfl
      | cons p xs => rcases p with ⟨n,a⟩; rfl
    · rw [encode,if_neg hl]
      simp [List.filter_cons,hl,ih]

theorem legal_skeleton (k : ℕ) (w : List Letter) (a b c : ℕ)
    (hs : StateOK k a b c) (hw : legalFrom k w a b c) :
    w.filter (fun l => decide (l≠1)) =
      List.replicate (k-a) 0 ++ List.replicate (k-c) 2 := by
  induction w generalizing a b c with
  | nil =>
    change a=k ∧ b=k ∧ c=k at hw
    rcases hw with ⟨rfl,rfl,rfl⟩
    simp
  | cons l w ih =>
    change stepOK k a b c l ∧ legalFrom k w (nextA a l) (nextB b l) (nextC c l) at hw
    have hn := (stepOK_iff_next_state k a b c l hs).mp hw.1
    have ht := ih _ _ _ hn hw.2
    fin_cases l
    · have ha : a<k := by
        have h : stepOK k a b c (0:Letter) := hw.1
        simp [stepOK] at h
        exact h.1
      have he : k-a = (k-(a+1))+1 := by omega
      simp [nextA,nextC] at ht
      simp [List.filter_cons,ht,he,List.replicate_succ]
    · simp [nextA,nextC] at ht
      simpa [List.filter_cons] using ht
    · have ha : a=k := by
        have h : stepOK k a b c (2:Letter) := hw.1
        simp [stepOK] at h
        exact h.1
      have hc : c<b := by
        have h : stepOK k a b c (2:Letter) := hw.1
        simp [stepOK] at h
        exact h.2
      have hb := hs.2.1
      have he : k-c = (k-(c+1))+1 := by omega
      simp [nextA,nextC,ha] at ht
      simp [List.filter_cons,ht,ha,he,List.replicate_succ]

theorem words_skeleton (k : ℕ) (w : List Letter) (hw : w ∈ words k) :
    (encode w).1.map Prod.snd = List.replicate k 0 ++ List.replicate k 2 := by
  have h := (mem_enumerate k (3*k) 0 0 0 w).mp hw
  rw [skeleton_encode,legal_skeleton k w 0 0 0 (by simp [StateOK]) h.2]
  simp

def dropsFrom (l : Letter) : List Letter → ℕ
  | [] => 0
  | a::w => (if a<l then 1 else 0) + dropsFrom a w

theorem desc_cons (l : Letter) (w : List Letter) : desc (l::w) = dropsFrom l w := by
  induction w generalizing l with
  | nil => rfl
  | cons a w ih =>
    have he : desc (l::a::w) = (if a<l then 1 else 0) + desc (a::w) := by
      by_cases h : a<l <;> simp [desc,h,Nat.add_comm]
    rw [he,ih,dropsFrom]

theorem desc_eq_drops (w : List Letter) : desc w = dropsFrom 0 w := by
  cases w with
  | nil => rfl
  | cons l w =>
    rw [desc_cons,dropsFrom]
    have h : ¬ l < 0 := not_lt_of_ge (Fin.zero_le l)
    simp [h]

theorem drops_replicate (l : Letter) (n : ℕ) (w : List Letter) :
    dropsFrom l (List.replicate n 1 ++ w) =
      if n=0 then dropsFrom l w else (if (1:Letter)<l then 1 else 0) + dropsFrom 1 w := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,dropsFrom,ih]
    by_cases hn : n=0 <;> simp [hn]

theorem legal_replicate (k n a b c : ℕ) (w : List Letter) :
    legalFrom k (List.replicate n 1 ++ w) a b c ↔
      (n=0 ∨ b+n≤a) ∧ legalFrom k w a (b+n) c := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,legalFrom]
    have he : stepOK k a b c (1:Letter) ↔ b<a := by simp [stepOK]
    rw [he,show nextA a (1:Letter)=a by simp [nextA],
      show nextB b (1:Letter)=b+1 by simp [nextB],
      show nextC c (1:Letter)=c by simp [nextC],ih]
    have hsum : b+1+n=b+(n+1) := by omega
    rw [hsum]
    simp only [Nat.succ_ne_zero,false_or]
    constructor
    · rintro ⟨hb,hn,hw⟩
      exact ⟨by omega,hw⟩
    · rintro ⟨hb,hw⟩
      exact ⟨by omega,Or.inr hb,hw⟩

#print axioms ShankarGaps.decode_encode
#print axioms ShankarGaps.encode_decode
#print axioms ShankarGaps.words_skeleton
#print axioms ShankarGaps.desc_eq_drops
#print axioms ShankarGaps.legal_replicate

end ShankarGaps
