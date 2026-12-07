import ShankarHalves
import ShankarBallotEnds

/-!
# Half-gap lists and run-coordinate pairs

A positive gap before a zero contributes one descent. Record its zero-based
position among possible positive gaps, and the cumulative count of middle
letters minus one. The inverse fills zero gaps and successive differences.
The recursive validity predicate is equivalent to strict coordinate order,
the ballot inequality, and the forced last endpoint.
-/
namespace ShankarRunCoordinates
open ShankarHalves ShankarBallotEnds ShankarReflection

abbrev Runs := List (ℕ×ℕ)

def ends : ℕ → ℕ → List ℕ → Runs
  | _,_,[] => []
  | a,b,g::u =>
    if g=0 then ends (a+1) b u
    else (a-1,b+g-1)::ends (a+1) (b+g) u

def RunOK (k r : ℕ) : ℕ → ℕ → Runs → Prop
  | a,b,[] => a ≤ k ∧ b=r
  | a,b,(i,j)::u =>
    a ≤ i+1 ∧ i+1 < k ∧ b < j+1 ∧ j ≤ i ∧ RunOK k r (i+2) (j+1) u

def fill (k : ℕ) : ℕ → ℕ → Runs → List ℕ
  | a,_,[] => List.replicate (k-a) 0
  | a,b,(i,j)::u => List.replicate (i+1-a) 0 ++ (j+1-b)::fill k (i+2) (j+1) u

theorem runOK_lower (k r a a' b : ℕ) (es : Runs) (ha : a ≤ a')
    (h : RunOK k r a' b es) : RunOK k r a b es := by
  cases es with
  | nil => exact ⟨ha.trans h.1,h.2⟩
  | cons p es =>
    rcases p with ⟨i,j⟩
    exact ⟨ha.trans h.1,h.2⟩

theorem runOK_start (k r a b : ℕ) (es : Runs) (h : RunOK k r a b es) :
    a ≤ k ∧ b ≤ r := by
  induction es generalizing a b with
  | nil => exact ⟨h.1,h.2.le⟩
  | cons p es ih =>
    rcases p with ⟨i,j⟩
    obtain ⟨ha,hk,hb,_,ht⟩ := h
    have ht' := ih _ _ ht
    exact ⟨by omega,by omega⟩

theorem ends_valid (k r a b : ℕ) (u : List ℕ)
    (ha : a+u.length=k) (hb : b+u.sum=r) (h : halfOK a b u) :
    RunOK k r a b (ends a b u) := by
  induction u generalizing a b with
  | nil => simp [ends,RunOK] at ha hb ⊢; omega
  | cons g u ih =>
    change b+g ≤ a ∧ halfOK (a+1) (b+g) u at h
    have hlen : a+1+u.length=k := by simp at ha; omega
    have hsum : b+g+u.sum=r := by simp at hb; omega
    have ht := ih (a+1) (b+g) hlen hsum h.2
    by_cases hg : g=0
    · subst g
      simp only [ends,if_true,Nat.add_zero] at ht ⊢
      exact runOK_lower k r a (a+1) b _ (by omega) ht
    · rw [ends,if_neg hg]
      have hai : a-1+1=a := by omega
      have hbj : b+g-1+1=b+g := by omega
      have ha2 : a-1+2=a+1 := by omega
      change a ≤ a-1+1 ∧ a-1+1 < k ∧ b < b+g-1+1 ∧
        b+g-1 ≤ a-1 ∧ RunOK k r (a-1+2) (b+g-1+1) (ends (a+1) (b+g) u)
      rw [hai,hbj,ha2]
      exact ⟨by omega,by omega,by omega,by omega,ht⟩

theorem ends_length (a b : ℕ) (u : List ℕ) : (ends a b u).length=weight u := by
  induction u generalizing a b with
  | nil => rfl
  | cons g u ih =>
    by_cases h : g=0 <;> simp [ends,weight,h,ih]

theorem halfOK_zeros (a b n : ℕ) (u : List ℕ) (h : b ≤ a) :
    halfOK a b (List.replicate n 0++u) ↔ halfOK (a+n) b u := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    change b+0 ≤ a ∧ halfOK (a+1) (b+0) (List.replicate n 0++u) ↔ _
    rw [Nat.add_zero,ih (a+1) (by omega)]
    simp [h,show a+1+n=a+(n+1) by omega]

theorem ends_zeros (a b n : ℕ) (u : List ℕ) :
    ends a b (List.replicate n 0++u)=ends (a+n) b u := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,ends,if_pos rfl,ih]
    rw [show a+1+n=a+(n+1) by omega]

theorem fill_valid (k r a b : ℕ) (es : Runs)
    (hb : b ≤ a) (h : RunOK k r a b es) :
    a+(fill k a b es).length=k ∧ b+(fill k a b es).sum=r ∧
      halfOK a b (fill k a b es) := by
  induction es generalizing a b with
  | nil =>
    obtain ⟨ha,hr⟩ := h
    simp only [fill,List.length_replicate,List.sum_replicate,mul_zero,Nat.add_zero]
    refine ⟨by omega,hr,?_⟩
    have he := halfOK_zeros a b (k-a) [] hb
    simpa [halfOK] using he.mpr trivial
  | cons p es ih =>
    rcases p with ⟨i,j⟩
    obtain ⟨ha,hk,hj,hji,ht⟩ := h
    obtain ⟨hl,hs,hok⟩ := ih (i+2) (j+1) (by omega) ht
    refine ⟨?_,?_,?_⟩
    · simp only [fill,List.length_append,List.length_replicate,List.length_cons]
      omega
    · simp only [fill,List.sum_append,List.sum_replicate,nsmul_zero,mul_zero,zero_add,List.sum_cons]
      omega
    · rw [fill,halfOK_zeros a b (i+1-a) _ hb,show a+(i+1-a)=i+1 by omega]
      change b+(j+1-b) ≤ i+1 ∧ halfOK (i+1+1) (b+(j+1-b)) (fill k (i+2) (j+1) es)
      rw [show b+(j+1-b)=j+1 by omega]
      exact ⟨by omega,hok⟩

theorem ends_fill (k r a b : ℕ) (es : Runs) (h : RunOK k r a b es) :
    ends a b (fill k a b es)=es := by
  induction es generalizing a b with
  | nil =>
    have he := ends_zeros a b (k-a) []
    simpa [fill,ends] using he
  | cons p es ih =>
    rcases p with ⟨i,j⟩
    obtain ⟨ha,hk,hj,hji,ht⟩ := h
    rw [fill,ends_zeros,show a+(i+1-a)=i+1 by omega,ends,
      if_neg (show j+1-b ≠ 0 by omega),show i+1-1=i by omega,
      show b+(j+1-b)=j+1 by omega,show j+1-1=j by omega]
    rw [ih _ _ ht]

theorem fill_start_zero (k r a b : ℕ) (es : Runs) (h : RunOK k r (a+1) b es) :
    fill k a b es=0::fill k (a+1) b es := by
  cases es with
  | nil =>
    have ha : a+1 ≤ k := h.1
    simp only [fill]
    rw [show k-a=k-(a+1)+1 by omega,List.replicate_succ]
  | cons p es =>
    rcases p with ⟨i,j⟩
    have ha : a+1 ≤ i+1 := h.1
    simp only [fill]
    rw [show i+1-a=i+1-(a+1)+1 by omega,List.replicate_succ,List.cons_append]

theorem fill_ends (k r a b : ℕ) (u : List ℕ)
    (ha : a+u.length=k) (hb : b+u.sum=r) (h : halfOK a b u) :
    fill k a b (ends a b u)=u := by
  induction u generalizing a b with
  | nil =>
    have he : a=k := by simpa using ha
    simp [ends,fill,he]
  | cons g u ih =>
    change b+g ≤ a ∧ halfOK (a+1) (b+g) u at h
    have hlen : a+1+u.length=k := by simp at ha; omega
    have hsum : b+g+u.sum=r := by simp at hb; omega
    have ht := ends_valid k r (a+1) (b+g) u hlen hsum h.2
    have hh := ih (a+1) (b+g) hlen hsum h.2
    by_cases hg : g=0
    · subst g
      simp only [Nat.add_zero] at ht hh
      rw [ends,if_pos rfl,fill_start_zero k r a b _ ht,hh]
    · rw [ends,if_neg hg,fill,show a-1+1=a by omega,show a-a=0 by omega,
        show b+g-1+1=b+g by omega,show b+g-b=g by omega,
        show a-1+2=a+1 by omega]
      simp [hh]

def lastB : ℕ → Runs → ℕ
  | b,[] => b
  | _,(_,j)::u => lastB (j+1) u

theorem lastB_append (b : ℕ) (u v : Runs) : lastB b (u++v)=lastB (lastB b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons p u ih => rcases p with ⟨i,j⟩; simp [lastB,ih]

theorem lastB_mem (b : ℕ) (es : Runs) :
    lastB b es=b ∨ ∃ p∈es, lastB b es=p.2+1 := by
  induction es generalizing b with
  | nil => exact Or.inl rfl
  | cons p es ih =>
    rcases p with ⟨i,j⟩
    rcases ih (j+1) with he | ⟨q,hq,he⟩
    · exact Or.inr ⟨(i,j),List.mem_cons_self,he⟩
    · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,he⟩

def Ordered (es : Runs) : Prop :=
  es.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2)

theorem runOK_characterization (k r a b : ℕ) (es : Runs) :
    RunOK k r a b es ↔ a ≤ k ∧
      (∀ p∈es, a ≤ p.1+1 ∧ p.1+1 < k ∧ b < p.2+1 ∧ p.2 ≤ p.1) ∧
      Ordered es ∧ lastB b es=r := by
  induction es generalizing a b with
  | nil => simp [RunOK,Ordered,lastB]
  | cons p es ih =>
    rcases p with ⟨i,j⟩
    constructor
    · rintro ⟨ha,hk,hj,hji,ht⟩
      obtain ⟨_,hp,hord,hl⟩ := (ih (i+2) (j+1)).mp ht
      refine ⟨by omega,?_,?_,hl⟩
      · intro p hp'
        rcases List.mem_cons.mp hp' with rfl | hmem
        · exact ⟨ha,hk,hj,hji⟩
        · obtain ⟨h₁,h₂,h₃,h₄⟩ := hp p hmem
          exact ⟨by omega,h₂,by omega,h₄⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_,hord⟩
        intro q hq
        have h := hp q hq
        exact ⟨by omega,by omega⟩
    · rintro ⟨_,hp,hord,hl⟩
      have h := hp (i,j) List.mem_cons_self
      obtain ⟨ha,hk,hj,hji⟩ := h
      obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hord
      refine ⟨ha,hk,hj,hji,(ih (i+2) (j+1)).mpr ⟨by omega,?_,htail,hl⟩⟩
      intro q hq
      have hq' := hp q (List.mem_cons_of_mem _ hq)
      have hq'' := hhead q hq
      exact ⟨by omega,hq'.2.1,by omega,hq'.2.2.2⟩

theorem runs_upper (k r a b : ℕ) (es : Runs) (h : RunOK k r a b es) :
    ∀ p∈es, p.2+1 ≤ r := by
  induction es generalizing a b with
  | nil => simp
  | cons p es ih =>
    rcases p with ⟨i,j⟩
    obtain ⟨_,_,_,_,ht⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (runOK_start k r (i+2) (j+1) es ht).2
    · exact ih _ _ ht q hq

def runPair (es : Runs) : ShankarReflection.Pair :=
  ((es.map Prod.fst).toFinset,(es.map Prod.snd).toFinset)

theorem finset_ofFn {n : ℕ} (a : Fin n → ℕ) :
    (List.ofFn a).toFinset = Finset.univ.image a := by
  ext i
  simp [List.mem_ofFn]

theorem runPair_injective (es es' : Runs) (h : Ordered es) (h' : Ordered es')
    (he : runPair es=runPair es') : es=es' := by
  have hA : (es.map Prod.fst).Sorted (· < ·) := by
    apply List.pairwise_map.mpr
    exact h.imp (fun h => h.1)
  have hA' : (es'.map Prod.fst).Sorted (· < ·) := by
    apply List.pairwise_map.mpr
    exact h'.imp (fun h => h.1)
  have hB : (es.map Prod.snd).Sorted (· < ·) := by
    apply List.pairwise_map.mpr
    exact h.imp (fun h => h.2)
  have hB' : (es'.map Prod.snd).Sorted (· < ·) := by
    apply List.pairwise_map.mpr
    exact h'.imp (fun h => h.2)
  have h1 : es.map Prod.fst=es'.map Prod.fst := by
    apply hA.eq_of_mem_iff hA'
    intro a
    have hh := congrArg Prod.fst he
    change (es.map Prod.fst).toFinset=(es'.map Prod.fst).toFinset at hh
    simpa using (show a∈(es.map Prod.fst).toFinset ↔ a∈(es'.map Prod.fst).toFinset by rw [hh])
  have h2 : es.map Prod.snd=es'.map Prod.snd := by
    apply hB.eq_of_mem_iff hB'
    intro a
    have hh := congrArg Prod.snd he
    change (es.map Prod.snd).toFinset=(es'.map Prod.snd).toFinset at hh
    simpa using (show a∈(es.map Prod.snd).toFinset ↔ a∈(es'.map Prod.snd).toFinset by rw [hh])
  have reconstruct : ∀ (u v : Runs), u.map Prod.fst=v.map Prod.fst →
      u.map Prod.snd=v.map Prod.snd → u=v := by
    intro u
    induction u with
    | nil =>
      intro v hu _
      cases v with
      | nil => rfl
      | cons p v => simp at hu
    | cons p u ih =>
      intro v h₁ h₂
      cases v with
      | nil => simp at h₁
      | cons q v =>
        simp only [List.map_cons,List.cons.injEq] at h₁ h₂
        have he : p=q := Prod.ext h₁.1 h₂.1
        subst q
        exact congrArg (List.cons p) (ih v h₁.2 h₂.2)
  exact reconstruct es es' h1 h2

theorem runPair_mem (k r d : ℕ) (hr : 0 < r) (es : Runs)
    (h : RunOK k r 0 0 es) (hl : es.length=d+1) :
    runPair es∈endpointPairs (k-1) (r-1) d := by
  classical
  obtain ⟨_,hp,hord,hfinal⟩ := (runOK_characterization k r 0 0 es).mp h
  let n := es.length
  let a : Fin n → ℕ := fun i => (es.get i).1
  let b : Fin n → ℕ := fun i => (es.get i).2
  have hfn : List.ofFn (fun i : Fin n => es.get i)=es := List.ofFn_get es
  have hf : (List.ofFn (fun i : Fin n => es.get i)).Pairwise
      (fun p q => p.1 < q.1 ∧ p.2 < q.2) := by rw [hfn]; exact hord
  have hm := List.pairwise_ofFn.mp hf
  have hma : StrictMono a := fun i j hij => (hm hij).1
  have hmb : StrictMono b := fun i j hij => (hm hij).2
  have hea : (runPair es).1=Finset.univ.image a := by
    change (es.map Prod.fst).toFinset=_
    rw [← hfn,List.map_ofFn]
    exact finset_ofFn a
  have heb : (runPair es).2=Finset.univ.image b := by
    change (es.map Prod.snd).toFinset=_
    rw [← hfn,List.map_ofFn]
    exact finset_ofFn b
  have hcardA : (runPair es).1.card=d+1 := by
    rw [hea,Finset.card_image_of_injective _ hma.injective]
    simp [n,hl]
  have hcardB : (runPair es).2.card=d+1 := by
    rw [heb,Finset.card_image_of_injective _ hmb.injective]
    simp [n,hl]
  have hsubA : (runPair es).1⊆Finset.range (k-1) := by
    rw [hea]
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    have he := hp (es.get i) (List.get_mem _ _)
    apply Finset.mem_range.mpr
    change (es.get i).1 < k-1
    have hlt := he.2.1
    omega
  have hsubB : (runPair es).2⊆Finset.range (r-1+1) := by
    rw [heb]
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    have he := runs_upper k r 0 0 es h (es.get i) (List.get_mem _ _)
    apply Finset.mem_range.mpr
    change (es.get i).2 < r-1+1
    omega
  have hlast : r-1∈(runPair es).2 := by
    rcases lastB_mem 0 es with h0 | ⟨q,hq,he⟩
    · omega
    · change r-1∈(es.map Prod.snd).toFinset
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨q,hq,by omega⟩
  have hpre : ∀ t, pref (runPair es).1 t  ≤  pref (runPair es).2 t := by
    rw [hea,heb]
    apply (ordered_iff_prefix n a b hma hmb).mp
    intro i
    exact (hp _ (List.get_mem es i)).2.2.2
  apply Finset.mem_filter.mpr
  exact ⟨(mem_allPairs _ _ _ _ _).mpr ⟨⟨hsubA,hcardA⟩,⟨hsubB,hcardB⟩⟩,hlast,hpre⟩

theorem endpointPair_runs (k r d : ℕ) (hr : 0 < r)
    (p : ShankarReflection.Pair) (hp : p∈endpointPairs (k-1) (r-1) d) :
    ∃ es : Runs, es.length=d+1 ∧ RunOK k r 0 0 es ∧ runPair es=p := by
  classical
  obtain ⟨a,b,ha,hb,hea,heb,hbounds,hlast⟩ := endpointPairs_ordered hp
  let es := List.ofFn (fun i : Fin (d+1) => (a i,b i))
  have hlen : es.length=d+1 := by simp [es]
  have hsort : Ordered es := by
    apply List.pairwise_ofFn.mpr
    intro i j h
    exact ⟨ha h,hb h⟩
  have hpoint : ∀ q∈es, 0 ≤ q.1+1 ∧ q.1+1 < k ∧ 0 < q.2+1 ∧ q.2 ≤ q.1 := by
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    have h := hbounds i
    exact ⟨by omega,by omega,by omega,h.2.2⟩
  have hend : lastB 0 es=r := by
    unfold es
    rw [List.ofFn_succ',List.concat_eq_append,lastB_append]
    change b (Fin.last d)+1=r
    omega
  have hOK := (runOK_characterization k r 0 0 es).mpr ⟨Nat.zero_le _,hpoint,hsort,hend⟩
  refine ⟨es,hlen,hOK,?_⟩
  apply Prod.ext
  · change (es.map Prod.fst).toFinset=p.1
    unfold es
    rw [List.map_ofFn,finset_ofFn]
    exact hea
  · change (es.map Prod.snd).toFinset=p.2
    unfold es
    rw [List.map_ofFn,finset_ofFn]
    exact heb

#print axioms ShankarRunCoordinates.fill_valid
#print axioms ShankarRunCoordinates.ends_fill
#print axioms ShankarRunCoordinates.fill_ends
#print axioms ShankarRunCoordinates.runPair_mem
#print axioms ShankarRunCoordinates.endpointPair_runs
#print axioms ShankarRunCoordinates.runPair_injective

end ShankarRunCoordinates
