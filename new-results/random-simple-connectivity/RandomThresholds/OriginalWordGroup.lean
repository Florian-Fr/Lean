import RandomThresholds.ActualLowerModels
import RandomThresholds.TopologyLocal

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open AbstractSimplicialComplex
open TriComplex

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

def originalDart {a b : Fin n} (hne : a≠b) (he : K.IsEdge a b) : Dart (OriginalEdge K) :=
  if h : a<b then (⟨(a,b),h,he⟩,false) else (⟨(b,a),lt_of_le_of_ne (le_of_not_gt h) hne.symm,he.symm⟩,true)

theorem originalDart_start {a b : Fin n} (hne : a≠b) (he : K.IsEdge a b) :
    (originalTriComplex K).start (originalDart K hne he) = a := by
  unfold originalDart
  split_ifs <;> rfl

theorem originalDart_finish {a b : Fin n} (hne : a≠b) (he : K.IsEdge a b) :
    (originalTriComplex K).finish (originalDart K hne he) = b := by
  unfold originalDart
  split_ifs <;> rfl

theorem originalDart_rev {a b : Fin n} (hne : a≠b) (he : K.IsEdge a b) :
    originalDart K hne.symm he.symm = (originalDart K hne he).rev := by
  unfold originalDart
  split_ifs <;> first | rfl | omega

/-- Encode a true simplicial edge as the unique original dart, omitting
degenerate edges without inserting fictitious tests. -/
def originalStep {a b : Fin n} (he : K.IsEdge a b) : (originalTriComplex K).WordClass a b := by
  by_cases h : a=b
  · subst b; exact WordClass.id a
  · exact WordClass.mk (show (originalTriComplex K).Walk a b [originalDart K h he] from
      by simpa only [originalDart_start,originalDart_finish] using Walk.single (X := originalTriComplex K) (originalDart K h he))

@[simp] theorem originalStep_self (a : Fin n) (he : K.IsEdge a a) :
    originalStep K he = WordClass.id a := by
  unfold originalStep
  simp

theorem originalStep_distinct {a b : Fin n} (hne : a≠b) (he : K.IsEdge a b) :
    originalStep K he = WordClass.mk (show (originalTriComplex K).Walk a b [originalDart K hne he] from
      by simpa only [originalDart_start,originalDart_finish] using Walk.single (X := originalTriComplex K) (originalDart K hne he)) := by
  unfold originalStep
  simp [hne]

theorem originalStep_reverse {a b : Fin n} (he : K.IsEdge a b) :
    originalStep K he.symm = (originalStep K he).inv := by
  by_cases h : a=b
  · subst b; simp
  · rw [originalStep_distinct K h he, originalStep_distinct K (Ne.symm h) he.symm,WordClass.inv_mk]
    unfold WordClass.mk
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change [originalDart K (Ne.symm h) he.symm] = reverseWord [originalDart K h he]
    simp [reverseWord]
    exact originalDart_rev K h he

theorem originalDart_of_lt {a b : Fin n} (h : a<b) (he : K.IsEdge a b) :
    originalDart K h.ne he = (⟨(a,b),h,he⟩,false) := by simp [originalDart,h]

theorem originalDart_of_gt {a b : Fin n} (h : b<a) (he : K.IsEdge a b) :
    originalDart K h.ne.symm he = (⟨(b,a),h,he.symm⟩,true) := by simp [originalDart,h.not_gt]

/-- The oriented boundary relation for a real sorted original triangle. -/
theorem originalStep_triangle_sorted {a b c : Fin n} (hab : a<b) (hbc : b<c)
    (ht : K.IsTriangle a b c) :
    (originalStep K ht.isEdge₁₂).comp (originalStep K ht.isEdge₂₃) = originalStep K ht.isEdge₁₃ := by
  let f : OriginalTriangle K := ⟨(a,b,c),hab,hbc,ht⟩
  let A := originalStep K ht.isEdge₁₂
  let B := originalStep K ht.isEdge₂₃
  let C := originalStep K ht.isEdge₁₃
  have H : (A.comp B).comp C.inv = WordClass.id a := by
    rw [← originalStep_reverse]
    unfold A B
    rw [originalStep_distinct K hab.ne,originalStep_distinct K hbc.ne,
      originalStep_distinct K (hab.trans hbc).ne.symm]
    rw [WordClass.comp_mk,WordClass.comp_mk]
    have hword : (originalTriComplex K).faceWord f =
      [originalDart K hab.ne ht.isEdge₁₂,originalDart K hbc.ne ht.isEdge₂₃,
        originalDart K (hab.trans hbc).ne.symm ht.isEdge₁₃.symm] := by
      rw [originalDart_of_lt K hab,originalDart_of_lt K hbc,originalDart_of_gt K (hab.trans hbc)]
      rfl
    have ht := WordClass.sound (PathRel.triangle (X:=originalTriComplex K) f)
    change WordClass.mk (X:=originalTriComplex K) _ = WordClass.id a at ht
    -- Both representatives have exactly the original triangle boundary.
    refine Eq.trans ?_ ht
    unfold WordClass.mk
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact hword.symm
  have H' := congrArg (fun p : (originalTriComplex K).WordClass a a => p.comp C) H
  simp only [WordClass.comp_assoc,WordClass.inv_comp,WordClass.comp_id,WordClass.id_comp] at H'
  exact H'


/-- The five other orientations of a genuine triangular relation. -/
theorem word_triangle_permutations {V E F : Type*} {X : TriComplex V E F}
    {a b c : V} (A : X.WordClass a b) (B : X.WordClass b c) (C : X.WordClass a c)
    (h : A.comp B = C) :
    C.comp B.inv = A ∧ A.inv.comp C = B ∧ B.comp C.inv = A.inv ∧
      C.inv.comp A = B.inv ∧ B.inv.comp A.inv = C.inv := by
  have h1 : C.comp B.inv = A := by rw [← h,WordClass.comp_assoc,WordClass.comp_inv,WordClass.comp_id]
  have h2 : A.inv.comp C = B := by rw [← h,← WordClass.comp_assoc,WordClass.inv_comp,WordClass.id_comp]
  have h3 : B.comp C.inv = A.inv := by
    rw [← h,WordClass.inv_comp_distrib,← WordClass.comp_assoc,WordClass.comp_inv,WordClass.id_comp]
  have h4 : C.inv.comp A = B.inv := by
    rw [← h,WordClass.inv_comp_distrib,WordClass.comp_assoc,WordClass.inv_comp,WordClass.comp_id]
  have h5 : B.inv.comp A.inv = C.inv := by rw [← h,WordClass.inv_comp_distrib]
  exact ⟨h1,h2,h3,h4,h5⟩

theorem originalStep_triangle {a b c : Fin n} (ht : K.IsTriangle a b c) :
    (originalStep K ht.isEdge₁₂).comp (originalStep K ht.isEdge₂₃) = originalStep K ht.isEdge₁₃ := by
  by_cases hab : a=b
  · subst b; simp
  by_cases hbc : b=c
  · subst c; simp
  by_cases hac : a=c
  · subst c
    rw [show originalStep K ht.isEdge₂₃ = (originalStep K ht.isEdge₁₂).inv from originalStep_reverse K ht.isEdge₁₂]
    simp
  obtain ⟨s,hS,ha,hb,hc⟩ := ht
  by_cases hab' : a<b
  · by_cases hbc' : b<c
    · exact originalStep_triangle_sorted K hab' hbc' ⟨s,hS,ha,hb,hc⟩
    · have hcb : c<b := lt_of_le_of_ne (le_of_not_gt hbc') (Ne.symm hbc)
      by_cases hac' : a<c
      · let T : K.IsTriangle a c b := ⟨s,hS,ha,hc,hb⟩
        have h := originalStep_triangle_sorted K hac' hcb T
        have H := (word_triangle_permutations _ _ _ h).1
        rw [← originalStep_reverse] at H
        exact H
      · have hca : c<a := lt_of_le_of_ne (le_of_not_gt hac') (Ne.symm hac)
        let T : K.IsTriangle c a b := ⟨s,hS,hc,ha,hb⟩
        have h := originalStep_triangle_sorted K hca hab' T
        have H := (word_triangle_permutations _ _ _ h).2.2.1
        rw [← originalStep_reverse,← originalStep_reverse] at H
        exact H
  · have hba : b<a := lt_of_le_of_ne (le_of_not_gt hab') (Ne.symm hab)
    by_cases hac' : a<c
    · let T : K.IsTriangle b a c := ⟨s,hS,hb,ha,hc⟩
      have h := originalStep_triangle_sorted K hba hac' T
      have H := (word_triangle_permutations _ _ _ h).2.1
      rw [← originalStep_reverse] at H
      exact H
    · have hca : c<a := lt_of_le_of_ne (le_of_not_gt hac') (Ne.symm hac)
      by_cases hbc' : b<c
      · let T : K.IsTriangle b c a := ⟨s,hS,hb,hc,ha⟩
        have h := originalStep_triangle_sorted K hbc' hca T
        have H := (word_triangle_permutations _ _ _ h).2.2.2.1
        rw [← originalStep_reverse,← originalStep_reverse] at H
        exact H
      · have hcb : c<b := lt_of_le_of_ne (le_of_not_gt hbc') (Ne.symm hbc)
        let T : K.IsTriangle c b a := ⟨s,hS,hc,hb,ha⟩
        have h := originalStep_triangle_sorted K hcb hba T
        have H := (word_triangle_permutations _ _ _ h).2.2.2.2
        rw [← originalStep_reverse,← originalStep_reverse,← originalStep_reverse] at H
        exact H

/-- Actual edge paths map to the actual original-cell groupoid. -/
def originalPathClass {a b : Fin n} : K.EdgePath a b → (originalTriComplex K).WordClass a b
  | .nil => WordClass.id _
  | .cons he p => (originalStep K he).comp (originalPathClass p)

theorem originalPathClass_append {a b c : Fin n} (p : K.EdgePath a b) (q : K.EdgePath b c) :
    originalPathClass K (p.append q) = (originalPathClass K p).comp (originalPathClass K q) := by
  induction p with
  | nil => simp [originalPathClass]
  | cons he p ih => simp [originalPathClass,ih,WordClass.comp_assoc]

theorem originalPathClass_step {a b : Fin n} {p q : K.EdgePath a b} (h : K.EdgePathStep p q) :
    originalPathClass K p = originalPathClass K q := by
  cases h with
  | loop_del p he q => simp [originalPathClass_append,originalPathClass]
  | loop_ins p he q => simp [originalPathClass_append,originalPathClass]
  | triangle_contract p hab hbc hac ht q =>
    simp only [originalPathClass_append,originalPathClass,← WordClass.comp_assoc (originalStep K hab)]
    rw [originalStep_triangle K ht]
  | triangle_expand p hab hbc hac ht q =>
    simp only [originalPathClass_append,originalPathClass,← WordClass.comp_assoc (originalStep K hab)]
    rw [originalStep_triangle K ht]

theorem originalPathClass_homotopic {a b : Fin n} {p q : K.EdgePath a b} (h : K.EdgePathHomotopic p q) :
    originalPathClass K p = originalPathClass K q := by
  induction h with
  | refl => rfl
  | tail h h' ih => exact ih.trans (originalPathClass_step K h')

def actualToWordClass {a b : Fin n} : K.EdgePathClass a b → (originalTriComplex K).WordClass a b :=
  Quotient.lift (originalPathClass K) (fun _ _ h => originalPathClass_homotopic K h)

theorem actualToWordClass_comp {a b c : Fin n} (p : K.EdgePathClass a b) (q : K.EdgePathClass b c) :
    actualToWordClass K (p.comp q) = (actualToWordClass K p).comp (actualToWordClass K q) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep p
  obtain ⟨q,rfl⟩ := Quotient.exists_rep q
  exact originalPathClass_append K p q

theorem actualToWordClass_id (a : Fin n) :
    actualToWordClass K (EdgePathClass.id a) = WordClass.id a := rfl

/-- Every actual original edge dart is represented by its simplicial
edge. This is the key surjectivity step, not an assumed realization
equivalence. -/
theorem original_step_of_dart (d : Dart (OriginalEdge K)) :
    ∃ he : K.IsEdge ((originalTriComplex K).start d) ((originalTriComplex K).finish d),
      originalStep K he = WordClass.ofDart d := by
  rcases d with ⟨e,b⟩
  cases b
  · refine ⟨e.property.2,?_⟩
    change originalStep K e.property.2 = _
    rw [originalStep_distinct K e.property.1.ne]
    unfold WordClass.ofDart WordClass.mk
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change [originalDart K e.property.1.ne e.property.2] = [(e,false)]
    rw [originalDart_of_lt K e.property.1]
  · refine ⟨e.property.2.symm,?_⟩
    change originalStep K e.property.2.symm = _
    rw [originalStep_distinct K e.property.1.ne.symm]
    unfold WordClass.ofDart WordClass.mk
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    change [originalDart K e.property.1.ne.symm e.property.2.symm] = [(e,true)]
    rw [originalDart_of_gt K e.property.1]

theorem originalPathClass_surj_walk {a b : Fin n} {w : List (Dart (OriginalEdge K))}
    (hw : (originalTriComplex K).Walk a b w) :
    ∃ p : K.EdgePath a b, originalPathClass K p = WordClass.mk hw := by
  induction hw with
  | nil v => exact ⟨.nil,rfl⟩
  | cons d hp ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨he,hd⟩ := original_step_of_dart K d
    refine ⟨.cons he q,?_⟩
    rw [originalPathClass,hd,hq,WordClass.ofDart,WordClass.comp_mk]

theorem actualToWordClass_surjective (a b : Fin n) :
    Function.Surjective (actualToWordClass K (a:=a) (b:=b)) := by
  intro p
  obtain ⟨⟨w,hw⟩,rfl⟩ := Quotient.exists_rep p
  obtain ⟨q,hq⟩ := originalPathClass_surj_walk K hw
  exact ⟨EdgePathClass.mk q,hq⟩

/-- Nontrivial actual original triangular-cell group forces nontrivial
fundamental group of the original geometric realization. -/
theorem fundamentalGroup_nontrivial_of_wordClass (r : Fin n)
    (h : Nontrivial ((originalTriComplex K).WordClass r r)) :
    Nontrivial (FundamentalGroup K.Realization (AbstractSimplicialComplex.vertex K r)) := by
  obtain ⟨u,v,huv⟩ := h.exists_pair_ne
  obtain ⟨u',hu'⟩ := actualToWordClass_surjective K r r u
  obtain ⟨v',hv'⟩ := actualToWordClass_surjective K r r v
  let e := K.edgePathGroupMulEquivFundamentalGroup r
  exact ⟨⟨e u',e v',fun he => huv (hu' ▸ hv' ▸ congrArg (actualToWordClass K) (e.injective he))⟩⟩

end RandomThresholds
