import ShankarRunCoordinates
import ShankarConvolution
import ShankarAnalytic

/-!
# Final bridge to the unchanged original conjecture

Finite sets of half-gap lists are counted by the checked endpoint
bijection. Their weighted self-convolution equals the original word
polynomial by the checked decomposition. The analytic theorem then
applies to the actual original polynomial.

The final theorem is unconditional. The full original development passed
Lean verification; ShankarAudit additionally checks the literal pattern
condition and the strengthened manuscript conclusions.
-/
noncomputable section
namespace ShankarBridge
open Polynomial
open Shankar ShankarHalves ShankarRunCoordinates ShankarBallotEnds ShankarConvolution

def candidates : ℕ → ℕ → Finset (List ℕ)
  | 0,_ => {[]}
  | n+1,r => (Finset.range (r+1)).biUnion fun g =>
      (candidates n r).image (List.cons g)

theorem mem_candidates (n r : ℕ) (u : List ℕ) :
    u∈candidates n r ↔ u.length=n ∧ ∀ g∈u, g≤r := by
  induction n generalizing u with
  | zero =>
    cases u with
    | nil => simp [candidates]
    | cons g u => simp [candidates]
  | succ n ih =>
    cases u with
    | nil => simp [candidates,Finset.mem_biUnion]
    | cons g u =>
      simp only [candidates,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,List.cons.injEq]
      constructor
      · rintro ⟨j,hj,v,hv,rfl,rfl⟩
        obtain ⟨hlen,hbound⟩ := (ih v).mp hv
        refine ⟨by simp [hlen],?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · omega
        · exact hbound a ha
      · rintro ⟨hlen,hbound⟩
        have hg := hbound g List.mem_cons_self
        exact ⟨g,by omega,u,(ih u).mpr
          ⟨by simpa using hlen,fun a ha => hbound a (List.mem_cons_of_mem _ ha)⟩,rfl,rfl⟩

theorem entry_le_sum (u : List ℕ) (g : ℕ) (h : g∈u) : g≤u.sum := by
  induction u with
  | nil => simp at h
  | cons a u ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

def halves (k r : ℕ) : Finset (List ℕ) := by
  classical
  exact (candidates k r).filter fun u => u.sum=r ∧ halfOK 0 0 u

theorem mem_halves (k r : ℕ) (u : List ℕ) :
    u∈halves k r ↔ u.length=k ∧ u.sum=r ∧ halfOK 0 0 u := by
  classical
  constructor
  · intro h
    obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp h
    exact ⟨((mem_candidates k r u).mp h₁).1,h₂,h₃⟩
  · rintro ⟨hl,hs,hok⟩
    apply Finset.mem_filter.mpr
    exact ⟨(mem_candidates k r u).mpr ⟨hl,fun g hg => hs ▸ entry_le_sum u g hg⟩,hs,hok⟩

theorem zero_sum_list (u : List ℕ) (h : u.sum=0) :
    u=List.replicate u.length 0 := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    have hg : g=0 := by simp at h; omega
    have hs : u.sum=0 := by simp at h; omega
    subst g
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons 0) (ih hs)

theorem weight_zeros (k : ℕ) : weight (List.replicate k 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,weight] at ih ⊢

theorem weight_zero_sum (u : List ℕ) (h : weight u=0) : u.sum=0 := by
  induction u with
  | nil => rfl
  | cons g u ih =>
    by_cases hg : g=0
    · have hh : weight u=0 := by simpa [weight,hg] using h
      simp [hg,ih hh]
    · simp [weight,hg] at h

theorem halves_zero (k : ℕ) : halves k 0={List.replicate k 0} := by
  classical
  ext u
  rw [mem_halves,Finset.mem_singleton]
  constructor
  · rintro ⟨hl,hs,_⟩
    simpa [hl] using zero_sum_list u hs
  · rintro rfl
    refine ⟨by simp,by simp,?_⟩
    have he := halfOK_zeros 0 0 k [] (by omega)
    simpa [halfOK] using he.mpr trivial

def halfPolynomial (k r : ℕ) : ℝ[X] := (halves k r).sum fun u => X^weight u

theorem halfPolynomial_coeff (k r d : ℕ) :
    (halfPolynomial k r).coeff d =
      (((halves k r).filter (fun u => weight u=d)).card:ℝ) := by
  classical
  unfold halfPolynomial
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_X_pow]
  have he : (∑ u∈halves k r, if d=weight u then (1:ℝ) else 0) =
      ∑ u∈halves k r, if weight u=d then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro u _
    simp [eq_comm]
  rw [he]
  exact Finset.sum_boole _ _

theorem half_count (k r d : ℕ) (hr : 0<r) :
    ((halves k r).filter (fun u => weight u=d+1)).card =
      (endpointPairs (k-1) (r-1) d).card := by
  classical
  apply Finset.card_nbij (fun u => runPair (ends 0 0 u))
  · intro u hu
    obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hu
    obtain ⟨hl,hs,hok⟩ := (mem_halves k r u).mp hm
    have hOK := ends_valid k r 0 0 u (by simpa using hl) (by simpa using hs) hok
    exact runPair_mem k r d hr _ hOK (by rw [ends_length,hw])
  · intro u hu v hv he
    obtain ⟨hl,hs,hok⟩ := (mem_halves k r u).mp (Finset.mem_filter.mp hu).1
    obtain ⟨hl',hs',hok'⟩ := (mem_halves k r v).mp (Finset.mem_filter.mp hv).1
    have huOK := ends_valid k r 0 0 u (by simpa using hl) (by simpa using hs) hok
    have hvOK := ends_valid k r 0 0 v (by simpa using hl') (by simpa using hs') hok'
    have hends := runPair_injective _ _
      ((runOK_characterization k r 0 0 _).mp huOK).2.2.1
      ((runOK_characterization k r 0 0 _).mp hvOK).2.2.1 he
    have hfill := congrArg (fill k 0 0) hends
    rw [fill_ends k r 0 0 u (by simpa using hl) (by simpa using hs) hok,
      fill_ends k r 0 0 v (by simpa using hl') (by simpa using hs') hok'] at hfill
    exact hfill
  · intro p hp
    obtain ⟨es,hl,hOK,hpair⟩ := endpointPair_runs k r d hr p hp
    let u := fill k 0 0 es
    obtain ⟨hlen,hs,hok⟩ := fill_valid k r 0 0 es (by omega) hOK
    have hends : ends 0 0 u=es := ends_fill k r 0 0 es hOK
    have hw : weight u=d+1 := by rw [← ends_length 0 0 u,hends,hl]
    refine ⟨u,?_,?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨(mem_halves k r u).mpr ⟨by simpa [u] using hlen,
        by simpa [u] using hs,hok⟩,hw⟩
    · change runPair (ends 0 0 u)=p
      rw [hends,hpair]

theorem halfPolynomial_eq_P (k r : ℕ) (hrk : r≤k) :
    halfPolynomial k r=P k r := by
  classical
  by_cases hr : r=0
  · subst r
    rw [P_zero_r,halfPolynomial,halves_zero,Finset.sum_singleton,weight_zeros,pow_zero]
  · ext d
    cases d with
    | zero =>
      rw [halfPolynomial_coeff,P_const_nonzero_r k r hr]
      have he : (halves k r).filter (fun u => weight u=0)=∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro u hu hw
        have hs := ((mem_halves k r u).mp hu).2.1
        exact hr (hs.symm.trans (weight_zero_sum u hw))
      simp [he]
    | succ d =>
      rw [halfPolynomial_coeff,half_count k r d (by omega),
        P_endpoint_count k r d (by omega) hrk]

abbrev HalfPair := List ℕ × List ℕ

def halfPairSet (k r s : ℕ) : Finset HalfPair := halves k r ×ˢ halves k s

def slice (k j : ℕ) : Finset HalfPair :=
  (Finset.antidiagonal j).biUnion fun rs => halfPairSet k rs.1 rs.2

def pairs (k : ℕ) : Finset HalfPair :=
  (Finset.range (k+1)).biUnion (slice k)

theorem slice_mem (k j : ℕ) (p : HalfPair) :
    p∈slice k j ↔ p.1.length=k ∧ p.2.length=k ∧ halfOK 0 0 p.1 ∧
      halfOK 0 0 p.2 ∧ p.1.sum+p.2.sum=j := by
  constructor
  · intro h
    obtain ⟨rs,hrs,hp⟩ := Finset.mem_biUnion.mp h
    have hj := Finset.mem_antidiagonal.mp hrs
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    obtain ⟨hl,hs,hok⟩ := (mem_halves _ _ _).mp hu
    obtain ⟨hl',hs',hok'⟩ := (mem_halves _ _ _).mp hv
    exact ⟨hl,hl',hok,hok',by omega⟩
  · rintro ⟨hl,hl',hu,hv,hj⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(p.1.sum,p.2.sum),Finset.mem_antidiagonal.mpr hj,?_⟩
    exact Finset.mem_product.mpr
      ⟨(mem_halves _ _ _).mpr ⟨hl,rfl,hu⟩,(mem_halves _ _ _).mpr ⟨hl',rfl,hv⟩⟩

theorem pairs_mem (k : ℕ) (p : HalfPair) :
    p∈pairs k ↔ p.1.length=k ∧ p.2.length=k ∧ halfOK 0 0 p.1 ∧
      halfOK 0 0 p.2 ∧ p.1.sum+p.2.sum≤k := by
  constructor
  · intro h
    obtain ⟨j,hj,hp⟩ := Finset.mem_biUnion.mp h
    have hj' := Finset.mem_range.mp hj
    obtain ⟨hl,hl',hu,hv,he⟩ := (slice_mem k j p).mp hp
    exact ⟨hl,hl',hu,hv,by omega⟩
  · rintro ⟨hl,hl',hu,hv,hj⟩
    exact Finset.mem_biUnion.mpr ⟨p.1.sum+p.2.sum,
      Finset.mem_range.mpr (by omega),(slice_mem _ _ _).mpr ⟨hl,hl',hu,hv,rfl⟩⟩

def pairWeight (p : HalfPair) : ℝ[X] := X^(weight p.1+weight p.2)

theorem pair_product_sum (k r s : ℕ) :
    (halfPairSet k r s).sum pairWeight=halfPolynomial k r*halfPolynomial k s := by
  unfold halfPairSet halfPolynomial
  rw [Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact pow_add X (weight u) (weight v)

theorem pairs_sum (k : ℕ) :
    (pairs k).sum pairWeight=convolution k := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k+1))) (slice k) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro p hi hj
    have he := ((slice_mem k i p).mp hi).2.2.2.2
    have he' := ((slice_mem k j p).mp hj).2.2.2.2
    exact hne (he.symm.trans he')
  unfold pairs convolution
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro j hj
  have hdisj' : Set.PairwiseDisjoint (↑(Finset.antidiagonal j))
      (fun rs : ℕ×ℕ => halfPairSet k rs.1 rs.2) := by
    intro rs _ rt _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha',hb'⟩ := Finset.mem_product.mp hp'
    have h₁ := ((mem_halves _ _ _).mp ha).2.1
    have h₂ := ((mem_halves _ _ _).mp ha').2.1
    have h₃ := ((mem_halves _ _ _).mp hb).2.1
    have h₄ := ((mem_halves _ _ _).mp hb').2.1
    exact hne (Prod.ext (h₁.symm.trans h₂) (h₃.symm.trans h₄))
  unfold slice
  rw [Finset.sum_biUnion hdisj']
  apply Finset.sum_congr rfl
  intro rs hrs
  have hsum := Finset.mem_antidiagonal.mp hrs
  have hj' := Finset.mem_range.mp hj
  rw [pair_product_sum,halfPolynomial_eq_P k rs.1 (by omega),
    halfPolynomial_eq_P k rs.2 (by omega)]

def makePair (k : ℕ) (p : HalfPair) : List Letter :=
  make p.1 (k-p.1.sum-p.2.sum) p.2

theorem makePair_mem (k : ℕ) (p : HalfPair) (hp : p∈pairs k) :
    makePair k p∈words k := by
  obtain ⟨hu,hv,h₁,h₂,hs⟩ := (pairs_mem k p).mp hp
  exact make_mem_words k p.1 p.2 _ hu hv h₁ h₂ (by omega)

theorem makePair_image (k : ℕ) (hk : 0<k) :
    (pairs k).image (makePair k)=words k := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    exact makePair_mem k p hp
  · intro hw
    obtain ⟨u,v,g,hu,hv,h₁,h₂,hs,he⟩ := words_decompose k hk w hw
    refine Finset.mem_image.mpr ⟨(u,v),(pairs_mem k (u,v)).mpr
      ⟨hu,hv,h₁,h₂,by change u.sum+v.sum≤k; omega⟩,?_⟩
    unfold makePair
    change make u (k-u.sum-v.sum) v=w
    rw [show k-u.sum-v.sum=g by omega,← he]

theorem makePair_injOn (k : ℕ) (hk : 0<k) :
    Set.InjOn (makePair k) (↑(pairs k)) := by
  intro p hp q hq he
  obtain ⟨hu,hv,_,_,_⟩ := (pairs_mem k p).mp hp
  obtain ⟨hu',hv',_,_,_⟩ := (pairs_mem k q).mp hq
  have h := make_injective k hk p.1 p.2 q.1 q.2 _ _ hu hv hu' hv' he
  exact Prod.ext h.1 h.2.1

theorem sourcePolynomial_eq_explicit (k : ℕ) (hk : 0<k) :
    sourcePolynomial k=ShankarCoefficients.explicitB k := by
  classical
  rw [sourcePolynomial_eq_enumerated,enumeratedPolynomial,← makePair_image k hk,
    Finset.sum_image (makePair_injOn k hk)]
  calc
    _ = (pairs k).sum pairWeight := by
      apply Finset.sum_congr rfl
      intro p _
      unfold makePair pairWeight
      rw [make_desc]
    _ = convolution k := pairs_sum k
    _ = ShankarCoefficients.explicitB k := convolution_eq_explicit k

theorem original_conjecture : Shankar.OriginalConjecture := by
  intro k hk
  unfold Shankar.RealRooted
  rw [sourcePolynomial_eq_explicit k hk]
  exact ShankarAnalytic.explicitB_real_rooted k hk

#print axioms ShankarBridge.half_count
#print axioms ShankarBridge.halfPolynomial_eq_P
#print axioms ShankarBridge.pairs_sum
#print axioms ShankarBridge.sourcePolynomial_eq_explicit
#print axioms ShankarBridge.original_conjecture

end ShankarBridge
