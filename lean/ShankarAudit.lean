import ShankarBridge

/-!
# Statement-level audit and the strengthened manuscript theorem

The paper's actual avoidance condition is expressed here directly,
rather than relying on the informal identification of the restricted class.
The previous proof of the original conjecture remains unchanged.
-/
noncomputable section
namespace ShankarAudit
open Shankar Polynomial

def Avoids231 {n : ℕ} (w : Fin n → Letter) : Prop :=
  ∀ i j l : Fin n, i < j → j < l → ¬ (w i = 1 ∧ w j = 2 ∧ w l = 0)

def PaperValid (k : ℕ) (w : Fin (3*k) → Letter) : Prop :=
  (∀ l : Letter, prefixCount w (3*k) l = k) ∧
  (∀ t : Fin (3*k+1), prefixCount w t.val 1 ≤ prefixCount w t.val 0 ∧
    prefixCount w t.val 2 ≤ prefixCount w t.val 1) ∧ Avoids231 w

theorem paperValid_iff_sourceValid (k : ℕ) (w : Fin (3*k) → Letter) :
    PaperValid k w ↔ sourceValid k w := by
  constructor
  · rintro ⟨hc,hp,ha⟩
    refine ⟨hc,hp,?_⟩
    intro j l hjl hpair
    let t : Fin (3*k+1) := ⟨j.val+1,by have := j.isLt; omega⟩
    have hz : 0 < prefixCount w t.val 2 :=
      (prefixCount_pos w t.val 2).mpr ⟨j,by simp [t],hpair.1⟩
    have hmid := lt_of_lt_of_le hz (hp t).2
    obtain ⟨i,hi,hi1⟩ := (prefixCount_pos w t.val 1).mp hmid
    have hne : i ≠ j := by
      intro he
      rw [he,hpair.1] at hi1
      exact (by decide : (2:Letter) ≠ 1) hi1
    have hlt : i < j := by
      change i.val < j.val
      change i.val < j.val+1 at hi
      have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    exact ha i j l hlt hjl ⟨hi1,hpair.1,hpair.2⟩
  · rintro ⟨hc,hp,ha⟩
    refine ⟨hc,hp,?_⟩
    intro i j l _ hjl hpattern
    exact ha j l hjl ⟨hpattern.2.1,hpattern.2.2⟩

def paperPolynomial (k : ℕ) : ℝ[X] := by
  classical
  exact (Finset.univ.filter (PaperValid k)).sum (fun w => X^sourceDesc w)

theorem paperPolynomial_eq (k : ℕ) : paperPolynomial k = sourcePolynomial k := by
  classical
  unfold paperPolynomial sourcePolynomial sourceWords
  have h : (Finset.univ.filter (PaperValid k)) = Finset.univ.filter (sourceValid k) := by
    ext w
    simp [paperValid_iff_sourceValid]
  rw [h]

theorem paper_conjecture (k : ℕ) (hk : 0 < k) : RealRooted (paperPolynomial k) := by
  rw [paperPolynomial_eq]
  exact ShankarBridge.original_conjecture k hk

theorem paper_coeff (k d : ℕ) (hk : 0 < k) :
    (paperPolynomial k).coeff d = if d ≤ k then ShankarCoefficients.bcoef k d else 0 := by
  rw [paperPolynomial_eq,ShankarBridge.sourcePolynomial_eq_explicit k hk,
    ShankarCoefficients.explicitB_coeff]

theorem paper_simple_negative (k : ℕ) (hk : 3 ≤ k) :
    RealRooted (paperPolynomial k) ∧ (paperPolynomial k).natDegree = k ∧
      (paperPolynomial k).roots.card = k ∧ (paperPolynomial k).roots.Nodup ∧
      ∀ r ∈ (paperPolynomial k).roots, r < 0 := by
  rw [paperPolynomial_eq,ShankarBridge.sourcePolynomial_eq_explicit k (by omega)]
  exact ShankarAnalytic.explicitB_exact_negative k hk

theorem paper_small_one : paperPolynomial 1 = 1 := by
  rw [paperPolynomial_eq,ShankarBridge.sourcePolynomial_eq_explicit 1 (by decide),
    ShankarAnalytic.explicitB_small_one]

theorem paper_small_two : paperPolynomial 2 = (1+X)^2 := by
  rw [paperPolynomial_eq,ShankarBridge.sourcePolynomial_eq_explicit 2 (by decide),
    ShankarAnalytic.explicitB_small_two]

theorem paper_degree (k : ℕ) (hk : 2 ≤ k) : (paperPolynomial k).natDegree = k := by
  by_cases h : 3 ≤ k
  · exact (paper_simple_negative k h).2.1
  · have he : k = 2 := by omega
    subst k
    have hbase : (1+X : ℝ[X]).natDegree = 1 := by
      rw [show (1+X : ℝ[X]) = X+C 1 by simp [add_comm], Polynomial.natDegree_X_add_C]
    rw [paper_small_two, Polynomial.natDegree_pow, hbase, mul_one]

#print axioms ShankarAudit.paperValid_iff_sourceValid
#print axioms ShankarAudit.paperPolynomial_eq
#print axioms ShankarAudit.paper_conjecture
#print axioms ShankarAudit.paper_coeff
#print axioms ShankarAudit.paper_simple_negative
#print axioms ShankarAudit.paper_degree

/-- The literal three-letter encoding is exactly relative order 231. -/
theorem pattern231_iff_order (a b c : Letter) :
    (a = 1 ∧ b = 2 ∧ c = 0) ↔ c < a ∧ a < b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem avoids231_iff_order {n : ℕ} (w : Fin n → Letter) :
    Avoids231 w ↔
      ∀ i j l : Fin n, i < j → j < l → ¬ (w l < w i ∧ w i < w j) := by
  simp only [Avoids231, pattern231_iff_order]

/-- The equivalence requires a nonzero polynomial: the zero polynomial
splits by convention but has every complex number as a zero. -/
theorem realRooted_iff_splits (p : ℝ[X]) (hp : p ≠ 0) :
    RealRooted p ↔ p.Splits (RingHom.id ℝ) := by
  constructor
  · intro h
    apply Polynomial.splits_id_of_splits Complex.ofRealHom
      (IsAlgClosed.splits_codomain p)
    intro a ha
    have hmap : p.map Complex.ofRealHom ≠ 0 :=
      (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
    have him := h a ((Polynomial.mem_roots hmap).mp ha)
    refine ⟨a.re, ?_⟩
    apply Complex.ext
    · rfl
    · exact him.symm
  · intro h
    exact ShankarRoots.all_complex_roots_real p hp
      (Polynomial.splits_iff_card_roots.mp h)

theorem paper_splits (k : ℕ) (hk : 0 < k) :
    (paperPolynomial k).Splits (RingHom.id ℝ) := by
  have hp : paperPolynomial k ≠ 0 := by
    rw [paperPolynomial_eq, ShankarBridge.sourcePolynomial_eq_explicit k hk]
    exact ShankarAnalytic.explicitB_ne_zero k
  exact (realRooted_iff_splits (paperPolynomial k) hp).mp (paper_conjecture k hk)

theorem paper_strict_interlacing (k : ℕ) (hk : 6 ≤ k) :
    ∃ r : Fin k → ℝ, StrictMono r ∧ (∀ i, r i < 0) ∧
      (∀ a : ℝ, a ∈ (ShankarRoots.auxH k).roots ↔ ∃ i, r i = a) ∧
      (∀ i : Fin k, ∃ b : ℝ, b ∈ (paperPolynomial k).roots ∧
        r i < b ∧ b < (Fin.snoc r (0 : ℝ) : Fin (k+1) → ℝ) i.succ) ∧
      (paperPolynomial k).roots.card = k ∧ (paperPolynomial k).roots.Nodup := by
  rw [paperPolynomial_eq, ShankarBridge.sourcePolynomial_eq_explicit k (by omega)]
  exact ShankarAnalytic.explicitB_strict_interlacing k hk

#print axioms ShankarAudit.pattern231_iff_order
#print axioms ShankarAudit.avoids231_iff_order
#print axioms ShankarAudit.realRooted_iff_splits
#print axioms ShankarAudit.paper_splits
#print axioms ShankarAudit.paper_strict_interlacing

end ShankarAudit
