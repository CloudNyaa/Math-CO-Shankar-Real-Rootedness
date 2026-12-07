import ShankarGaps

/-!
# Exact two-half decomposition of the original words

A half is a list of the numbers of middle letters preceding consecutive
outer letters, viewed from either end of the word. The central gap is
kept separate. We prove legality, lengths, descent weights, and
existence/uniqueness of the decomposition; this is a bridge to the
ballot endpoint counts, not a replacement of the original word definition.
-/
namespace ShankarHalves
open Shankar ShankarGaps

structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def ok (k : ℕ) (s : State) : Prop := StateOK k s.a s.b s.c
def next (s : State) (l : Letter) : State :=
  ⟨nextA s.a l,nextB s.b l,nextC s.c l⟩

def Path (k : ℕ) : List Letter → State → State → Prop
  | [],s,t => s=t
  | l::w,s,t => stepOK k s.a s.b s.c l ∧ Path k w (next s l) t

theorem path_legal (k : ℕ) (w : List Letter) (s : State) :
    Path k w s ⟨k,k,k⟩ ↔ legalFrom k w s.a s.b s.c := by
  induction w generalizing s with
  | nil => cases s; simp [Path,legalFrom,State.mk.injEq]
  | cons l w ih => simp [Path,legalFrom,ih,next]

theorem path_append (k : ℕ) (w v : List Letter) (s t : State) :
    Path k (w++v) s t ↔ ∃ u, Path k w s u ∧ Path k v u t := by
  induction w generalizing s with
  | nil => simp [Path]
  | cons l w ih =>
    simp only [List.cons_append,Path,ih]
    constructor
    · rintro ⟨h,u,hu,hv⟩
      exact ⟨u,⟨h,hu⟩,hv⟩
    · rintro ⟨u,⟨h,hu⟩,hv⟩
      exact ⟨h,u,hu,hv⟩

theorem path_end_ok (k : ℕ) (w : List Letter) (s t : State)
    (hs : ok k s) (h : Path k w s t) : ok k t := by
  induction w generalizing s with
  | nil =>
    change s=t at h
    simpa [← h] using hs
  | cons l w ih =>
    change stepOK k s.a s.b s.c l ∧ Path k w (next s l) t at h
    apply ih (next s l) ?_ h.2
    exact (stepOK_iff_next_state k s.a s.b s.c l hs).mp h.1

def flip (l : Letter) : Letter := if l=0 then 2 else if l=2 then 0 else 1

@[simp] theorem flip_flip (l : Letter) : flip (flip l)=l := by
  fin_cases l <;> rfl

def flipState (k : ℕ) (s : State) : State := ⟨k-s.c,k-s.b,k-s.a⟩

theorem flip_ok (k : ℕ) (s : State) (h : ok k s) : ok k (flipState k s) := by
  rcases s with ⟨a,b,c⟩
  simp only [ok,StateOK,flipState] at h ⊢
  obtain ⟨hc,hb,ha,hac⟩ := h
  refine ⟨by omega,by omega,by omega,?_⟩
  intro h
  by_cases h0 : c=0
  · omega
  · have := hac (by omega)
    omega

theorem reverse_next (k : ℕ) (s : State) (l : Letter) (hs : ok k s)
    (h : stepOK k s.a s.b s.c l) :
    next (flipState k (next s l)) (flip l) = flipState k s := by
  have hn : ok k (next s l) := (stepOK_iff_next_state k s.a s.b s.c l hs).mp h
  rcases s with ⟨a,b,c⟩
  fin_cases l <;>
    simp [ok,StateOK,next,flip,flipState,nextA,nextB,nextC,State.mk.injEq] at hs hn ⊢ <;> omega

def mirror (w : List Letter) : List Letter := w.reverse.map flip

theorem mirror_cons (l : Letter) (w : List Letter) :
    mirror (l::w)=mirror w++[flip l] := by simp [mirror,List.reverse_cons]

theorem mirror_append (w v : List Letter) : mirror (w++v)=mirror v++mirror w := by
  simp [mirror,List.reverse_append]

@[simp] theorem mirror_mirror (w : List Letter) : mirror (mirror w)=w := by
  simp [mirror,List.map_reverse,List.map_map,Function.comp_def]

@[simp] theorem mirror_length (w : List Letter) : (mirror w).length=w.length := by
  simp [mirror]

theorem path_mirror (k : ℕ) (w : List Letter) (s t : State)
    (hs : ok k s) (h : Path k w s t) :
    Path k (mirror w) (flipState k t) (flipState k s) := by
  induction w generalizing s with
  | nil =>
    change s=t at h
    subst t
    rfl
  | cons l w ih =>
    change stepOK k s.a s.b s.c l ∧ Path k w (next s l) t at h
    have hn : ok k (next s l) := (stepOK_iff_next_state k s.a s.b s.c l hs).mp h.1
    rw [mirror_cons,path_append]
    refine ⟨flipState k (next s l),ih _ hn h.2,?_⟩
    have he := reverse_next k s l hs h.1
    refine ⟨(stepOK_iff_next_state k _ _ _ _ (flip_ok k _ hn)).mpr ?_,he⟩
    change ok k (next (flipState k (next s l)) (flip l))
    rw [he]
    exact flip_ok k s hs

def leftWord : List ℕ → List Letter
  | [] => []
  | g::u => List.replicate g 1 ++ 0::leftWord u

def rightWord (v : List ℕ) : List Letter := mirror (leftWord v)

theorem mirror_middle (n : ℕ) : mirror (List.replicate n 1)=List.replicate n 1 := by
  simp [mirror,flip]

theorem rightWord_cons (g : ℕ) (v : List ℕ) :
    rightWord (g::v) = rightWord v ++ 2::List.replicate g 1 := by
  unfold rightWord
  rw [leftWord,mirror_append,mirror_cons,mirror_middle]
  simp [flip,List.append_assoc]

def halfOK : ℕ → ℕ → List ℕ → Prop
  | _,_,[] => True
  | a,b,g::u => b+g≤a ∧ halfOK (a+1) (b+g) u

theorem halfOK_bound (a b : ℕ) (u : List ℕ) (hba : b≤a) (h : halfOK a b u) :
    b+u.sum≤a+u.length := by
  induction u generalizing a b with
  | nil => simpa using hba
  | cons g u ih =>
    change b+g≤a ∧ halfOK (a+1) (b+g) u at h
    have hh := ih (a+1) (b+g) (by omega) h.2
    simp only [List.sum_cons,List.length_cons]
    omega

theorem path_middle (k n a b c : ℕ) (w : List Letter) (t : State) (hb : b≤a) :
    Path k (List.replicate n 1 ++ w) ⟨a,b,c⟩ t ↔
      b+n≤a ∧ Path k w ⟨a,b+n,c⟩ t := by
  induction n generalizing b with
  | zero => simp [hb]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Path]
    have he : next ⟨a,b,c⟩ (1:Letter) = ⟨a,b+1,c⟩ := by simp [next,nextA,nextB,nextC]
    rw [he]
    change stepOK k a b c 1 ∧ Path k (List.replicate n 1 ++ w) ⟨a,b+1,c⟩ t ↔ _
    have hs : stepOK k a b c 1 ↔ b<a := by simp [stepOK]
    rw [hs]
    by_cases h : b<a
    · rw [ih (b+1) (by omega),show b+1+n=b+(n+1) by omega]
      simp [h]
    · have hn : ¬ b+(n+1)≤a := by omega
      simp [h,hn]

theorem path_left (k a b : ℕ) (u : List ℕ) (w : List Letter) (t : State)
    (hb : b≤a) (ha : a≤k) :
    Path k (leftWord u++w) ⟨a,b,0⟩ t ↔
      a+u.length≤k ∧ halfOK a b u ∧ Path k w ⟨a+u.length,b+u.sum,0⟩ t := by
  induction u generalizing a b with
  | nil =>
    simp [leftWord,halfOK,ha]
  | cons g u ih =>
    rw [leftWord,List.append_assoc,List.cons_append,path_middle k g a b 0 _ t hb]
    rw [Path]
    have he : next ⟨a,b+g,0⟩ (0:Letter) = ⟨a+1,b+g,0⟩ := by simp [next,nextA,nextB,nextC]
    rw [he]
    have hs : stepOK k a (b+g) 0 0 ↔ a<k := by simp [stepOK]
    change b+g≤a ∧ stepOK k a (b+g) 0 0 ∧
      Path k (leftWord u++w) ⟨a+1,b+g,0⟩ t ↔ _
    rw [hs]
    by_cases h : b+g≤a
    · by_cases ha' : a<k
      · rw [ih (a+1) (b+g) (by omega) (by omega)]
        simp only [halfOK,h,ha',true_and,List.length_cons,List.sum_cons]
        rw [show a+1+u.length=a+(u.length+1) by omega,show b+g+u.sum=b+(g+u.sum) by omega]
      · have hz' : ¬ a+(u.length+1)≤k := by omega
        simp [ha',hz']
    · simp [halfOK,h]

theorem leftWord_length (u : List ℕ) : (leftWord u).length=u.length+u.sum := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    simp only [leftWord,List.length_append,List.length_replicate,List.length_cons,List.sum_cons,ih]
    omega

theorem rightWord_length (v : List ℕ) : (rightWord v).length=v.length+v.sum := by
  simp [rightWord,leftWord_length]

theorem path_right (k b : ℕ) (v : List ℕ) (hv : v.length=k) (hb : b≤k) :
    Path k (rightWord v) ⟨k,b,0⟩ ⟨k,k,k⟩ ↔
      b+v.sum=k ∧ halfOK 0 0 v := by
  constructor
  · intro h
    have hs : ok k ⟨k,b,0⟩ := by simp [ok,StateOK,hb]
    have hh := path_mirror k _ _ _ hs h
    simp only [rightWord,mirror_mirror,flipState,Nat.sub_self,Nat.sub_zero] at hh
    have hp : Path k (leftWord v++[]) ⟨0,0,0⟩ ⟨k,k-b,0⟩ := by simpa using hh
    rw [path_left k 0 0 v [] _ (by omega) (by omega),hv] at hp
    have he : (⟨k,v.sum,0⟩ : State)=⟨k,k-b,0⟩ := by simpa [Path] using hp.2.2
    have he' := congrArg State.b he
    exact ⟨by simp at he'; omega,hp.2.1⟩
  · rintro ⟨hsum,hok⟩
    have hp : Path k (leftWord v++[]) ⟨0,0,0⟩ ⟨k,v.sum,0⟩ := by
      rw [path_left k 0 0 v [] _ (by omega) (by omega)]
      simp [hv,hok,Path]
    have hh := path_mirror k (leftWord v) ⟨0,0,0⟩ ⟨k,v.sum,0⟩
      (by simp [ok,StateOK]) (by simpa using hp)
    simpa [rightWord,flipState,show k-v.sum=b by omega] using hh

def make (u : List ℕ) (g : ℕ) (v : List ℕ) : List Letter :=
  leftWord u ++ List.replicate g 1 ++ rightWord v

theorem make_legal (k : ℕ) (u v : List ℕ) (g : ℕ) (hu : u.length=k) (hv : v.length=k) :
    legalFrom k (make u g v) 0 0 0 ↔
      halfOK 0 0 u ∧ halfOK 0 0 v ∧ u.sum+g+v.sum=k := by
  rw [← path_legal k (make u g v) ⟨0,0,0⟩]
  unfold make
  rw [List.append_assoc,path_left k 0 0 u _ _ (by omega) (by omega)]
  simp only [hu,zero_add,le_refl,true_and]
  by_cases hh : halfOK 0 0 u
  · simp only [hh,true_and]
    have hb : u.sum≤k := by
      have h := halfOK_bound 0 0 u (by omega) hh
      simpa [hu] using h
    rw [path_middle k g k u.sum 0 _ _ hb]
    by_cases h : u.sum+g≤k
    · rw [path_right k (u.sum+g) v hv h]
      simp only [h,true_and]
      tauto
    · have he : u.sum+g+v.sum≠k := by omega
      simp [h,he]
  · simp [hh]

theorem make_length (u v : List ℕ) (g : ℕ) :
    (make u g v).length=u.length+v.length+u.sum+g+v.sum := by
  simp only [make,List.length_append,leftWord_length,rightWord_length,List.length_replicate]
  omega

def weight (u : List ℕ) : ℕ := (u.filter (fun g => decide (g≠0))).length

theorem drops_left (u : List ℕ) (w : List Letter) :
    dropsFrom 0 (leftWord u++w)=weight u+dropsFrom 0 w := by
  induction u with
  | nil => simp [leftWord,weight]
  | cons g u ih =>
    rw [leftWord,List.append_assoc,List.cons_append,drops_replicate]
    by_cases h : g=0
    · simp [h,dropsFrom,ih,weight]
    · simp [h,dropsFrom,ih,weight,Nat.add_assoc,Nat.add_left_comm]

def lastFrom (l : Letter) : List Letter → Letter
  | [] => l
  | a::w => lastFrom a w

theorem drops_append (l : Letter) (w v : List Letter) :
    dropsFrom l (w++v)=dropsFrom l w+dropsFrom (lastFrom l w) v := by
  induction w generalizing l with
  | nil => simp [dropsFrom,lastFrom]
  | cons a w ih => simp [dropsFrom,lastFrom,ih,Nat.add_assoc]

theorem drops_right (v : List ℕ) (l : Letter) :
    dropsFrom l (rightWord v)=weight v := by
  induction v generalizing l with
  | nil => rfl
  | cons g v ih =>
    rw [rightWord_cons,drops_append,ih,dropsFrom]
    have hl : ¬ (2:Letter)<lastFrom l (rightWord v) := by
      generalize lastFrom l (rightWord v)=a
      fin_cases a <;> decide
    rw [if_neg hl,zero_add]
    have he : dropsFrom 2 (List.replicate g 1) = if g=0 then 0 else 1 := by
      have h := drops_replicate (2:Letter) g []
      simpa [dropsFrom] using h
    rw [he]
    by_cases h : g=0 <;> simp [weight,h,Nat.add_comm]

theorem make_desc (u v : List ℕ) (g : ℕ) : desc (make u g v)=weight u+weight v := by
  rw [desc_eq_drops]
  unfold make
  rw [List.append_assoc,drops_left,drops_replicate]
  by_cases h : g=0 <;> simp [h,drops_right]

theorem decodeBlocks_append (u v : List (ℕ×Letter)) :
    decodeBlocks (u++v)=decodeBlocks u++decodeBlocks v := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rcases p with ⟨g,l⟩
    simp [decodeBlocks,ih,List.append_assoc]

theorem decode_left (u : List ℕ) :
    decodeBlocks (u.map fun g => (g,(0:Letter)))=leftWord u := by
  induction u with
  | nil => rfl
  | cons g u ih => simp [decodeBlocks,leftWord,ih]

theorem decode_right (v : List ℕ) (t g : ℕ) :
    decodeBlocks ((g,(2:Letter))::v.reverse.map (fun a => (a,(2:Letter)))) ++
      List.replicate t 1 = List.replicate g 1 ++ rightWord (t::v) := by
  induction v generalizing t with
  | nil => simp [rightWord_cons,rightWord,leftWord,mirror,decodeBlocks,List.append_assoc,flip]
  | cons a v ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    rw [← List.cons_append,decodeBlocks_append]
    have hsingle : decodeBlocks [(a,(2:Letter))] = List.replicate a 1 ++ [2] := by
      simp [decodeBlocks]
    rw [hsingle]
    -- Regroup at the preceding half and use its final gap.
    rw [show (decodeBlocks ((g,(2:Letter))::v.reverse.map (fun a => (a,(2:Letter)))) ++
        (List.replicate a 1 ++ [2])) ++ List.replicate t 1 =
        (decodeBlocks ((g,(2:Letter))::v.reverse.map (fun a => (a,(2:Letter)))) ++
          List.replicate a 1) ++ 2::List.replicate t 1 by simp [List.append_assoc]]
    rw [ih a,rightWord_cons t (a::v)]
    simp [List.append_assoc]

def pack (u : List ℕ) (g : ℕ) : List ℕ → GapCode
  | [] => (u.map (fun a => (a,0)),g)
  | t::v => (u.map (fun a => (a,0)) ++ (g,2)::v.reverse.map (fun a => (a,2)),t)

theorem decode_pack (u v : List ℕ) (g : ℕ) : decode (pack u g v)=make u g v := by
  cases v with
  | nil => simp [pack,decode,decode_left,make,rightWord,leftWord,mirror]
  | cons t v =>
    simp only [pack,decode,decodeBlocks_append,decode_left,make]
    rw [List.append_assoc,decode_right]
    simp [List.append_assoc]

theorem encode_make (u v : List ℕ) (g : ℕ) : encode (make u g v)=pack u g v := by
  rw [← decode_pack]
  apply encode_decode
  cases v with
  | nil =>
    intro p hp
    have hh := List.mem_map.mp hp
    obtain ⟨a,_,rfl⟩ := hh
    exact (by decide : (0:Letter)≠1)
  | cons t v =>
    intro p hp
    change p ∈ u.map (fun a => (a,(0:Letter))) ++
      (g,(2:Letter))::v.reverse.map (fun a => (a,(2:Letter))) at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : (0:Letter)≠1)
    · rcases List.mem_cons.mp h with rfl | h
      · exact (by decide : (2:Letter)≠1)
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact (by decide : (2:Letter)≠1)

theorem uniform_blocks (xs : List (ℕ×Letter)) (l : Letter) (n : ℕ)
    (h : xs.map Prod.snd=List.replicate n l) :
    ∃ u : List ℕ, u.length=n ∧ xs=u.map (fun a => (a,l)) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons p xs => simp at h
  | succ n ih =>
    cases xs with
    | nil => simp [List.replicate_succ] at h
    | cons p xs =>
      rcases p with ⟨g,a⟩
      simp only [List.map_cons,List.replicate_succ,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      obtain ⟨u,hu,he⟩ := ih xs h
      exact ⟨g::u,by simp [hu],by simp [he]⟩

theorem split_blocks (xs : List (ℕ×Letter)) (a c : ℕ)
    (h : xs.map Prod.snd=List.replicate a 0++List.replicate c 2) :
    ∃ u v : List ℕ, u.length=a ∧ v.length=c ∧
      xs=u.map (fun g => (g,(0:Letter)))++v.map (fun g => (g,(2:Letter))) := by
  induction a generalizing xs with
  | zero =>
    obtain ⟨v,hv,he⟩ := uniform_blocks xs 2 c (by simpa using h)
    exact ⟨[],v,rfl,hv,by simpa using he⟩
  | succ a ih =>
    cases xs with
    | nil => simp [List.replicate_succ] at h
    | cons p xs =>
      rcases p with ⟨g,l⟩
      simp only [List.map_cons,List.replicate_succ,List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      obtain ⟨u,v,hu,hv,he⟩ := ih xs h
      exact ⟨g::u,v,by simp [hu],hv,by simp [he]⟩

theorem words_decompose (k : ℕ) (hk : 0<k) (w : List Letter) (hw : w∈words k) :
    ∃ u v : List ℕ, ∃ g : ℕ, u.length=k ∧ v.length=k ∧
      halfOK 0 0 u ∧ halfOK 0 0 v ∧ u.sum+g+v.sum=k ∧ w=make u g v := by
  obtain ⟨u,v,hu,hv,he⟩ := split_blocks _ k k (words_skeleton k w hw)
  cases v with
  | nil => simp at hv; omega
  | cons g v =>
    let t := (encode w).2
    let q := t::v.reverse
    have hq : q.length=k := by simpa [q] using hv
    have hpack : encode w=pack u g q := by
      apply Prod.ext
      · simpa [pack,q] using he
      · rfl
    have hword : w=make u g q := by
      rw [← decode_encode w,hpack,decode_pack]
    have hlegal := (mem_enumerate k (3*k) 0 0 0 w).mp hw |>.2
    rw [hword,make_legal k u q g hu hq] at hlegal
    exact ⟨u,q,g,hu,hq,hlegal.1,hlegal.2.1,hlegal.2.2,hword⟩

theorem make_mem_words (k : ℕ) (u v : List ℕ) (g : ℕ)
    (hu : u.length=k) (hv : v.length=k) (h₁ : halfOK 0 0 u)
    (h₂ : halfOK 0 0 v) (h₃ : u.sum+g+v.sum=k) : make u g v∈words k := by
  apply (mem_enumerate k (3*k) 0 0 0 _).mpr
  exact ⟨by rw [make_length,hu,hv]; omega,(make_legal k u v g hu hv).mpr ⟨h₁,h₂,h₃⟩⟩

theorem make_injective (k : ℕ) (hk : 0<k) (u v u' v' : List ℕ) (g g' : ℕ)
    (hu : u.length=k) (hv : v.length=k) (hu' : u'.length=k) (hv' : v'.length=k)
    (h : make u g v=make u' g' v') : u=u' ∧ v=v' ∧ g=g' := by
  have he := congrArg encode h
  rw [encode_make,encode_make] at he
  cases v with
  | nil => simp at hv; omega
  | cons t v =>
    cases v' with
    | nil => simp at hv'; omega
    | cons t' v' =>
      have hb := congrArg Prod.fst he
      have ht := congrArg Prod.snd he
      change t=t' at ht
      change u.map (fun a => (a,(0:Letter)))++(g,(2:Letter))::v.reverse.map (fun a => (a,(2:Letter))) =
        u'.map (fun a => (a,(0:Letter)))++(g',(2:Letter))::v'.reverse.map (fun a => (a,(2:Letter))) at hb
      have htake := congrArg (List.take k) hb
      have hl : (u.map (fun a => (a,(0:Letter)))).length=k := by simp [hu]
      have hl' : (u'.map (fun a => (a,(0:Letter)))).length=k := by simp [hu']
      have hmaps : u.map (fun a => (a,(0:Letter)))=u'.map (fun a => (a,(0:Letter))) := by
        simpa [List.take_append,hl,hl'] using htake
      have huu : u=u' := by
        have h := congrArg (List.map Prod.fst) hmaps
        simpa [List.map_map,Function.comp_def] using h
      subst u'
      have htail := List.append_cancel_left hb
      have hgg : g=g' := congrArg Prod.fst (List.cons.inj htail).1
      have hvv := congrArg (List.map Prod.fst) (List.cons.inj htail).2
      have hrev : v.reverse=v'.reverse := by simpa [List.map_map,Function.comp_def] using hvv
      have hvv' : v=v' := by simpa using congrArg List.reverse hrev
      exact ⟨rfl,by rw [ht,hvv'],hgg⟩

#print axioms ShankarHalves.path_mirror
#print axioms ShankarHalves.make_legal
#print axioms ShankarHalves.make_desc
#print axioms ShankarHalves.words_decompose
#print axioms ShankarHalves.make_mem_words
#print axioms ShankarHalves.make_injective

end ShankarHalves
