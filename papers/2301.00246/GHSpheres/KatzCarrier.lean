module

public import TopComb.Nerve.Polyhedron
public import TauCeti.Topology.Homotopy.Extension.Prod
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractible carriers for the face posets in Remark 5.7

A nested family of contractible sets indexed by the nonempty faces carries a
continuous map on the weak realization. Any two carried maps are homotopic.
Both statements use the same extension along the skeleton filtration, with or
without prescribed data at the two ends of a cylinder.
-/

@[expose] public section

noncomputable section

namespace GHSpheres.Katz

open AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb
open TauCeti (HasHomotopyExtensionProperty)
open scoped unitInterval

variable {ι Y : Type*} [TopologicalSpace Y] {K : AbstractSimplicialComplex ι}

/-- A contractible set in the target for each face, nested under inclusion of faces. -/
structure Carrier (K : AbstractSimplicialComplex ι) (Y : Type*) [TopologicalSpace Y] where
  sets : Finset ι → Set Y
  mono : ∀ {s u}, s ∈ K → u ∈ K → s ⊆ u → sets s ⊆ sets u
  contractible : ∀ s ∈ K, ContractibleSpace (sets s)

namespace Carrier

/-- The map takes each simplex into the assigned set. -/
def Carries (D : Carrier K Y) (f : C(K.Realization, Y)) : Prop :=
  ∀ x : K.Realization, f x ∈ D.sets x.1.support

theorem fill {X : Type*} [TopologicalSpace X] {A : Set X} (ha : IsClosed A)
    (he : HasHomotopyExtensionProperty A) {S : Set Y} (hs : ContractibleSpace S)
    (f : X → Y) (hf : ContinuousOn f A) (hm : Set.MapsTo f A S) :
    ∃ g : C(X, Y), (∀ x, g x ∈ S) ∧ Set.EqOn g f A := by
  obtain ⟨y, hy⟩ := id_nullhomotopic S
  let F : C(A, S) := ⟨fun x => ⟨f x, hm x.2⟩, hf.domRestrict.subtype_mk _⟩
  have h : (ContinuousMap.const A y).Homotopic F := by
    simpa using hy.symm.comp (ContinuousMap.Homotopic.refl F)
  obtain ⟨H⟩ := h
  obtain ⟨G, -, hG⟩ := he.exists_extension_of_isClosed ha
    (.const X y) H.toContinuousMap H.map_zero_left
  refine ⟨⟨fun x => (G (1, x)).1, continuous_subtype_val.comp
    (G.continuous.comp (continuous_const.prodMk continuous_id))⟩, fun x => (G (1, x)).2, ?_⟩
  intro x hx
  exact congrArg Subtype.val ((hG 1 ⟨x, hx⟩).trans (H.map_one_left _))

def cut (K : AbstractSimplicialComplex ι) (n : ℕ) : PreAbstractSimplicialComplex ι where
  faces := {s | s ∈ K ∧ s.card ≤ n}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨(K.isRelLowerSet_faces hs.1).1, fun t ht hn => ?_⟩
    exact ⟨(K.isRelLowerSet_faces hs.1).2 ht hn, (Finset.card_le_card ht).trans hs.2⟩

theorem hep {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (Q : PreAbstractSimplicialComplex ι) :
    HasHomotopyExtensionProperty
      {x : {x : K.Realization // x.1.support ∈ P} | x.1.1.support ∈ Q} := by
  let e := P.topRealizationHomeomorph hP
  have h := (Nerve.hasHomotopyExtensionProperty_support_mem Q P).image e
  have hs (x : {x : (⊤ : AbstractSimplicialComplex ι).Realization // x.1.support ∈ P}) :
      (e x).1.1 = x.1.1 :=
    Finsupp.ext fun i => congrFun (P.topRealizationHomeomorph_val hP x) i
  refine Eq.mp (congrArg HasHomotopyExtensionProperty (Eq.symm ?_)) h
  ext x
  constructor
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change (e.symm x).1.1.support ∈ Q
    rw [← hs, e.apply_symm_apply]
    exact hx
  · rintro ⟨x, hx, rfl⟩
    change (e x).1.1.support ∈ Q
    exact (congrArg (fun z : ι →₀ ℝ => z.support ∈ Q) (hs x)).mpr hx

theorem simplex_le {s : Finset ι} (hs : s ∈ K) :
    simplex s ≤ K.toPreAbstractSimplicialComplex := by
  intro s h
  exact (K.isRelLowerSet_faces hs).2 (mem_simplex.mp h).2 (mem_simplex.mp h).1


abbrev Piece (K : AbstractSimplicialComplex ι) (s : Finset ι) :=
  {x : K.Realization // x.1.support ∈ simplex s}

private def Good (D : Carrier K Y) (n : ℕ) (F : I × K.Realization → Y) : Prop :=
  (∀ p : I × K.Realization, p.2.1.support.card ≤ n → F p ∈ D.sets p.2.1.support) ∧
    ∀ s ∈ K, s.card ≤ n → Continuous (fun p : I × Piece K s => F (p.1, p.2.1))

variable {D : Carrier K Y} {n : ℕ} {F : I × K.Realization → Y}

private theorem Good.continuous (h : Good D n F) :
    Continuous (fun p : I × {x : K.Realization // x.1.support ∈ cut K n} =>
      F (p.1, p.2.1)) := by
  have hle : cut K n ≤ K.toPreAbstractSimplicialComplex := fun _ hm => hm.1
  apply (continuous_prod_subtype_iff_faceInclusion hle).mpr
  intro s hs
  have hs' : s ∈ simplex s := mem_simplex.mpr ⟨(K.isRelLowerSet_faces hs.1).1, Finset.Subset.refl _⟩
  exact (h.2 s hs.1 hs.2).comp
    (continuous_fst.prodMk (((continuous_faceInclusion K ⟨s, hs.1⟩).comp continuous_snd).subtype_mk
      (fun p => support_faceInclusion_mem (simplex_le hs.1) hs' p.2)))

variable {T : Set I} {B : I × K.Realization → Y}

private def Given (D : Carrier K Y) (T : Set I) (B : I × K.Realization → Y) : Prop :=
  HasHomotopyExtensionProperty T ∧ ContinuousOn B (T ×ˢ Set.univ) ∧
    ∀ p : I × K.Realization, p.1 ∈ T → B p ∈ D.sets p.2.1.support

private theorem Good.on_face (h : Good D n F) (hB : Given D T B)
    (he : Set.EqOn F B (T ×ˢ Set.univ)) (s : Finset ι) (hs : s ∈ K) :
    ∃ g : C(I × Piece K s, Y), (∀ p, g p ∈ D.sets s) ∧
      ∀ p : I × Piece K s, p.1 ∈ T ∨ p.2.1.1.support.card ≤ n →
        g p = F (p.1, p.2.1) := by
  let A := {x : Piece K s | x.1.1.support ∈ cut K n}
  have ha : HasHomotopyExtensionProperty A := hep (simplex_le hs) (cut K n)
  let R := fun p : I × Piece K s => (p.1, p.2.1)
  have hr : Continuous R := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hc₁ : ContinuousOn (F ∘ R) (T ×ˢ Set.univ) := by
    have hm : Set.MapsTo R (T ×ˢ Set.univ) (T ×ˢ Set.univ) := fun _ hp => ⟨hp.1, trivial⟩
    exact (hB.2.1.comp hr.continuousOn hm).congr (fun _ hp => he (hm hp))
  have hc₂ : ContinuousOn (F ∘ R) (Set.univ ×ˢ A) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact h.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
        (fun p => p.2.2)))
  have hc := hc₁.union_of_isClosed hc₂ (hB.1.isClosed.prod isClosed_univ)
    (isClosed_univ.prod ha.isClosed)
  have hp := hB.1.prod_univ_union_univ_prod hB.1.isClosed ha ha.isClosed
  obtain ⟨g, hg, heq⟩ := fill hp.isClosed hp (D.contractible s hs) (F ∘ R) hc
    (by
      intro p hm
      apply D.mono (support_mem K p.2.1) hs (mem_simplex.mp p.2.2).2
      rcases hm with h₁ | h₂
      · change F (R p) ∈ _
        rw [he (show R p ∈ T ×ˢ Set.univ from ⟨h₁.1, trivial⟩)]
        exact hB.2.2 (R p) h₁.1
      exact h.1 (R p) h₂.2.2)
  refine ⟨g, hg, fun p h' => heq ?_⟩
  rcases h' with ht | hn
  · exact Or.inl ⟨ht, trivial⟩
  exact Or.inr ⟨trivial, support_mem K p.2.1, hn⟩


theorem self_piece (x : K.Realization) :
    x.1.support ∈ simplex x.1.support :=
  mem_simplex.mpr ⟨(K.isRelLowerSet_faces (support_mem K x)).1, Finset.Subset.refl _⟩

private theorem Good.next (h : Good D n F) (hB : Given D T B)
    (he : Set.EqOn F B (T ×ˢ Set.univ)) :
    ∃ G, Good D (n + 1) G ∧ Set.EqOn G B (T ×ˢ Set.univ) ∧
      ∀ p : I × K.Realization, p.2.1.support.card ≤ n → G p = F p := by
  choose g hg heq using h.on_face hB he
  let G := fun p : I × K.Realization =>
    g _ (support_mem K p.2) (p.1, ⟨p.2, self_piece p.2⟩)
  have agree (p : I × K.Realization) (hp : p.2.1.support.card ≤ n) : G p = F p :=
    heq _ _ _ (Or.inr hp)
  refine ⟨G, ⟨fun p _ => hg _ _ _, ?_⟩, ?_, agree⟩
  · intro s hs hn
    apply (g s hs).continuous.congr
    intro p
    by_cases hp : p.2.1.1.support.card ≤ n
    · exact (heq s hs p (Or.inr hp)).trans (agree (p.1, p.2.1) hp).symm
    obtain ⟨t, x, hx⟩ := p
    have he' : s = x.1.support :=
      (Finset.eq_of_subset_of_card_le (mem_simplex.mp hx).2
        (hn.trans (Nat.lt_of_not_ge hp))).symm
    subst s
    rfl
  · intro p hp
    exact (heq _ _ _ (Or.inl hp.1)).trans (he hp)

private theorem Given.extend (hB : Given D T B) :
    ∃ G : C(I × K.Realization, Y), (∀ p, G p ∈ D.sets p.2.1.support) ∧
      Set.EqOn G B (T ×ˢ Set.univ) := by
  have hzero : Good D 0 B := by
    refine ⟨fun p hp => ?_, fun s hs hn => ?_⟩
    · exact ((K.isRelLowerSet_faces (support_mem K p.2)).1.ne_empty
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hp))).elim
    exact ((K.isRelLowerSet_faces hs).1.ne_empty
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn))).elim
  let Stage (n : ℕ) := {F : I × K.Realization → Y //
    Good D n F ∧ Set.EqOn F B (T ×ˢ Set.univ)}
  have step (n : ℕ) (f : Stage n) : ∃ g : Stage (n + 1),
      ∀ p : I × K.Realization, p.2.1.support.card ≤ n → g.val p = f.val p := by
    obtain ⟨g, hg, he, ha⟩ := f.property.1.next hB f.property.2
    exact ⟨⟨g, hg, he⟩, ha⟩
  choose update hu using step
  let seq : (n : ℕ) → Stage n :=
    Nat.rec (motive := Stage) ⟨B, hzero, Set.eqOn_refl ..⟩ update
  let G := fun p : I × K.Realization => (seq p.2.1.support.card).val p
  have stable (p : I × K.Realization) (n : ℕ) (hn : p.2.1.support.card ≤ n) :
      (seq n).val p = G p := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hu n (seq n) p hn).trans ih
  have hg : Continuous G := by
    apply continuous_prod_iff_faceInclusion.mpr
    intro s
    have hs : s.1 ∈ simplex s.1 :=
      mem_simplex.mpr ⟨(K.isRelLowerSet_faces s.2).1, Finset.Subset.refl _⟩
    let j := fun x : StandardSimplex s.1 => (⟨faceInclusion K s x,
      support_faceInclusion_mem (simplex_le s.2) hs x⟩ : Piece K s.1)
    have hj : Continuous j := (continuous_faceInclusion K s).subtype_mk _
    apply (((seq s.1.card).property.1.2 s.1 s.2 le_rfl).comp
      (continuous_fst.prodMk (hj.comp continuous_snd))).congr
    intro p
    exact stable (p.1, (j p.2).1) _ (Finset.card_le_card (mem_simplex.mp (j p.2).2).2)
  exact ⟨⟨G, hg⟩, fun p => (seq _).property.1.1 p le_rfl, fun p hp =>
    (seq p.2.1.support.card).property.2 hp⟩


/-- Nested contractible sets on a simplicial complex carry a map of its realization. -/
theorem exists_map (D : Carrier K Y) : ∃ f, D.Carries f := by
  let B : I × K.Realization → Y := fun p =>
    letI := D.contractible _ (support_mem K p.2)
    (Classical.arbitrary (D.sets p.2.1.support)).1
  have hB : Given D ∅ B :=
    ⟨TauCeti.hasHomotopyExtensionProperty_empty, by simp, fun _ hp => hp.elim⟩
  obtain ⟨G, hG, -⟩ := hB.extend
  exact ⟨⟨fun x => G (0, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => hG (0, x)⟩

/-- Any two maps carried by the same contractible sets are homotopic. -/
theorem homotopic (D : Carrier K Y) {f g : C(K.Realization, Y)}
    (hf : D.Carries f) (hg : D.Carries g) : f.Homotopic g := by
  let B : I × K.Realization → Y := fun p => if p.1 = 0 then f p.2 else g p.2
  have hB : Given D {0, 1} B := by
    refine ⟨TauCeti.hasHomotopyExtensionProperty_zero_one, ?_, ?_⟩
    · rw [show ({0, 1} : Set I) = {0} ∪ {1} from rfl, Set.union_prod]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod isClosed_univ)
        (isClosed_singleton.prod isClosed_univ)
      · refine (f.continuous.comp continuous_snd).continuousOn.congr fun p hp => ?_
        exact ite_eq_left (show p.1 = 0 from hp.1)
      refine (g.continuous.comp continuous_snd).continuousOn.congr fun p hp => ?_
      exact ite_eq_right (show p.1 ≠ 0 by rw [show p.1 = 1 from hp.1]; exact one_ne_zero)
    · intro p _
      unfold B
      split
      · exact hf p.2
      exact hg p.2
  obtain ⟨G, -, he⟩ := hB.extend
  refine ⟨⟨G, fun x => ?_, fun x => ?_⟩⟩
  · exact (he (show ((0 : I), x) ∈ ({0, 1} : Set I) ×ˢ Set.univ from by simp)).trans
      (ite_eq_left rfl)
  exact (he (show ((1 : I), x) ∈ ({0, 1} : Set I) ×ˢ Set.univ from by simp)).trans
    (ite_eq_right one_ne_zero)

end Carrier

end GHSpheres.Katz
