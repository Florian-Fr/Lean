module

public import GHSpheres.KatzCarrier
import TopComb.Simplicial.StraightLine

@[expose] public section

/-!
# A parametric carrier comparison for Remark 5.7

Over each simplex the parameter ranges over a closed subset of the source. This
subset decreases as the simplex grows, whereas the target carrier increases.
The boundary homotopies therefore restrict to the parameters for every larger
simplex and extend there by the homotopy extension property. Local compactness
permits evaluation on the graph of a map into the weak realization using just
finitely many simplices at a time.
-/

noncomputable section

namespace GHSpheres.Katz.Carrier

open AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb
open TauCeti (HasHomotopyExtensionProperty)
open scoped unitInterval Topology

variable {ι X : Type*} [TopologicalSpace X] {K : AbstractSimplicialComplex ι}

namespace Parametric

/-- Homotopies are constructed on products of parameter sets and simplices. -/
private abbrev Ambient (K : AbstractSimplicialComplex ι) (X : Type*) := X × I × K.Realization

private def block (K : AbstractSimplicialComplex ι) (U : Finset ι → Set X)
    (s : Finset ι) : Set (Ambient K X) :=
  U s ×ˢ Set.univ ×ˢ poly K (simplex s)

private def Valid (U : Finset ι → Set X) (p : Ambient K X) : Prop :=
  p.1 ∈ U p.2.2.1.support

variable {U : Finset ι → Set X} {D : Carrier K X} {f : C(K.Realization, X)}
  {F : X × I × K.Realization → X} {n : ℕ}

private structure Data (D : Carrier K X) (U : Finset ι → Set X) (f : C(K.Realization, X)) :
    Prop where
  carries : D.Carries f
  mono : ∀ s ∈ K, ∀ t ∈ K, s ⊆ t → U t ⊆ U s
  closed : ∀ s ∈ K, IsClosed (U s)
  sub : ∀ s ∈ K, U s ⊆ D.sets s

private structure Stage (D : Carrier K X) (U : Finset ι → Set X) (f : C(K.Realization, X))
    (n : ℕ) (F : Ambient K X → X) : Prop where
  cont : ∀ s ∈ K, s.card ≤ n → ContinuousOn F (block K U s)
  maps : ∀ p : Ambient K X, Valid U p → p.2.2.1.support.card ≤ n →
    F p ∈ D.sets p.2.2.1.support
  zero : ∀ p : Ambient K X, Valid U p → p.2.1 = 0 → F p = f p.2.2
  one : ∀ p : Ambient K X, Valid U p → p.2.1 = 1 → F p = p.1

private theorem Data.valid (h : Data D U f) {s : Finset ι} (hs : s ∈ K)
    {p : Ambient K X} (hp : p ∈ block K U s) : Valid U p :=
  h.mono _ (support_mem K _) s hs (mem_simplex.mp hp.2.2).2 hp.1

/-- Continuity on the part of the skeleton using vertices in a fixed finite set. -/
private theorem Stage.cont_on (a : Stage D U f n F) (h : Data D U f) (s : Finset ι) :
    ContinuousOn F {p : Ambient K X | Valid U p ∧ p.2.2.1.support ⊆ s ∧
      p.2.2.1.support.card ≤ n} := by
  classical
  let J := s.powerset.filter fun t => t ∈ K ∧ t.card ≤ n
  have hm (t : J) : t.val ∈ K ∧ t.val.card ≤ n := (Finset.mem_filter.mp t.property).2
  refine ((locallyFinite_of_finite (fun t : J => block K U t.val)).continuousOn_iUnion
    (fun t => (h.closed _ (hm t).1).prod
      (isClosed_univ.prod (isClosed_poly _ (simplex_le (hm t).1))))
    (fun t => a.cont _ (hm t).1 (hm t).2)).mono ?_
  rintro p ⟨hv, hp, hn⟩
  exact Set.mem_iUnion.mpr ⟨⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hp, support_mem K _, hn⟩⟩, hv, trivial, self_piece p.2.2⟩

private abbrev Domain (K : AbstractSimplicialComplex ι) (U : Finset ι → Set X) (s : Finset ι) :=
  U s × I × Piece K s

private def point {s : Finset ι} (p : Domain K U s) : Ambient K X :=
  (p.1.1, p.2.1, p.2.2.1)

omit [TopologicalSpace X] in
private theorem point_mem {s : Finset ι} (p : Domain K U s) : point p ∈ block K U s :=
  ⟨p.1.2, trivial, p.2.2.2⟩

private theorem continuous_point {s : Finset ι} :
    Continuous (point : Domain K U s → Ambient K X) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

private theorem Stage.on_block (a : Stage D U f n F) (h : Data D U f)
    (s : Finset ι) (hs : s ∈ K) :
    ∃ g : C(Domain K U s, X), (∀ p, g p ∈ D.sets s) ∧
      ∀ p : Domain K U s, p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2.1.1.support.card ≤ n →
        g p = F (point p) := by
  let A := {x : Piece K s | x.1.1.support ∈ cut K n}
  have ha : HasHomotopyExtensionProperty A := hep (simplex_le hs) (cut K n)
  let B := ({0, 1} : Set I) ×ˢ (Set.univ : Set (Piece K s)) ∪ (Set.univ ×ˢ A)
  have hb : HasHomotopyExtensionProperty B := ha.zero_one_prod_univ_union_univ_prod ha.isClosed
  have hc := hb.univ_prod (Y := U s) hb.isClosed
  let r := (point : Domain K U s → Ambient K X)
  have hv (p : Domain K U s) : Valid U (r p) := h.valid hs (point_mem p)
  let t := (fun p : Domain K U s => p.2.1)
  have ht : Continuous t := continuous_fst.comp continuous_snd
  have hz : ContinuousOn (F ∘ r) (t ⁻¹' {0}) := by
    have h₀ : Continuous (fun p : Domain K U s => f (r p).2.2) :=
      f.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_point))
    exact h₀.continuousOn.congr fun p hp => a.zero _ (hv p) hp
  have ho : ContinuousOn (F ∘ r) (t ⁻¹' {1}) := by
    have h₁ : Continuous (fun p : Domain K U s => (r p).1) := continuous_fst.comp continuous_point
    exact h₁.continuousOn.congr fun p hp => a.one _ (hv p) hp
  have he := hz.union_of_isClosed ho (isClosed_singleton.preimage ht)
    (isClosed_singleton.preimage ht)
  have hl : ContinuousOn (F ∘ r) ((Set.univ : Set (U s)) ×ˢ (Set.univ ×ˢ A)) := by
    refine (a.cont_on h s).comp continuous_point.continuousOn ?_
    exact fun p hp => ⟨hv p, (mem_simplex.mp p.2.2.2).2, hp.2.2.2⟩
  have hc' := he.union_of_isClosed hl
    ((isClosed_singleton.preimage ht).union (isClosed_singleton.preimage ht))
    (isClosed_univ.prod (isClosed_univ.prod ha.isClosed))
  have hcont : ContinuousOn (F ∘ r) ((Set.univ : Set (U s)) ×ˢ B) := by
    refine hc'.mono ?_
    rintro p ⟨-, ⟨he, -⟩ | hl⟩
    · exact Or.inl he
    · exact Or.inr ⟨trivial, hl⟩
  have hm : Set.MapsTo (F ∘ r) ((Set.univ : Set (U s)) ×ˢ B) (D.sets s) := by
    rintro p ⟨-, ⟨h01, -⟩ | hl⟩
    · rcases h01 with h0 | h1
      · rw [Function.comp_apply, a.zero _ (hv p) h0]
        exact D.mono (support_mem K _) hs (mem_simplex.mp p.2.2.2).2 (h.carries _)
      · rw [Function.comp_apply, a.one _ (hv p) h1]
        exact h.sub _ hs p.1.2
    · exact D.mono (support_mem K _) hs (mem_simplex.mp p.2.2.2).2
        (a.maps _ (hv p) hl.2.2)
  obtain ⟨g, hg, heq⟩ :=
    fill (isClosed_univ.prod hb.isClosed) hc (D.contractible s hs) (F ∘ r) hcont hm
  refine ⟨g, hg, fun p hp => heq ⟨trivial, ?_⟩⟩
  rcases hp with h0 | h1 | hn
  · exact Or.inl ⟨Or.inl h0, trivial⟩
  · exact Or.inl ⟨Or.inr h1, trivial⟩
  exact Or.inr ⟨trivial, support_mem K _, hn⟩

private def restrictBlock {s : Finset ι} (p : block K U s) : Domain K U s :=
  (⟨p.1.1, p.2.1⟩, p.1.2.1, ⟨p.1.2.2, p.2.2.2⟩)

private theorem continuous_restrictBlock {s : Finset ι} :
    Continuous (restrictBlock : block K U s → Domain K U s) :=
  ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))

private theorem Stage.step (a : Stage D U f n F) (h : Data D U f) :
    ∃ G, Stage D U f (n + 1) G ∧
      ∀ p : Ambient K X, Valid U p → p.2.2.1.support.card ≤ n → G p = F p := by
  classical
  choose g hg he using a.on_block h
  let G := fun p : Ambient K X =>
    if hp : Valid U p then
      g _ (support_mem K p.2.2) (⟨p.1, hp⟩, p.2.1, ⟨p.2.2, self_piece p.2.2⟩)
    else F p
  have eq (p : Ambient K X) (hp : Valid U p)
      (hs : p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.2.1.support.card ≤ n) : G p = F p := by
    rw [show G p = _ from dite_eq_left hp]
    exact he _ _ _ hs
  refine ⟨G, ⟨?_, ?_, fun p hp hz => (eq p hp (.inl hz)).trans (a.zero p hp hz),
    fun p hp ho => (eq p hp (.inr (.inl ho))).trans (a.one p hp ho)⟩,
    fun p hp hn => eq p hp (.inr (.inr hn))⟩
  · intro s hs hc
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ((g s hs).continuous.comp continuous_restrictBlock).congr
    intro p
    change g s hs (restrictBlock p) = G p.1
    have hv := h.valid hs p.2
    by_cases hn : p.1.2.2.1.support.card ≤ n
    · exact (he s hs (restrictBlock p) (.inr (.inr hn))).trans
        (eq p.1 hv (.inr (.inr hn))).symm
    have hsub := (mem_simplex.mp p.2.2.2).2
    have heq := (Finset.eq_of_subset_of_card_le hsub (hc.trans (Nat.lt_of_not_ge hn))).symm
    rw [show G p.val = _ from dite_eq_left hv]
    obtain ⟨⟨x, t, y⟩, hp⟩ := p
    change s = y.val.support at heq
    subst s
    rfl
  · intro p hp _
    rw [show G p = _ from dite_eq_left hp]
    exact hg _ _ _

private theorem Data.extend (h : Data D U f) : ∃ G, ∀ n, Stage D U f n G := by
  let F := fun p : Ambient K X => if p.2.1 = 0 then f p.2.2 else p.1
  have a : Stage D U f 0 F := by
    refine ⟨?_, ?_, fun p _ hz => ite_eq_left hz, fun p _ ho => ite_eq_right ?_⟩
    · intro s hs hn
      exact ((K.isRelLowerSet_faces hs).1.ne_empty
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn))).elim
    · intro p _ hn
      exact ((K.isRelLowerSet_faces (support_mem K p.2.2)).1.ne_empty
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn))).elim
    · rw [ho]
      exact one_ne_zero
  let A (n : ℕ) := {P : Ambient K X → X // Stage D U f n P}
  have update (n : ℕ) (P : A n) : ∃ Q : A (n + 1),
      ∀ p : Ambient K X, Valid U p → p.2.2.1.support.card ≤ n → Q.val p = P.val p := by
    obtain ⟨G, hg, he⟩ := P.property.step h
    exact ⟨⟨G, hg⟩, he⟩
  choose u hu using update
  let seq : (n : ℕ) → A n := Nat.rec (motive := A) ⟨F, a⟩ u
  let G := fun p : Ambient K X => (seq p.2.2.1.support.card).val p
  have stable (p : Ambient K X) (hp : Valid U p) (n : ℕ) (hn : p.2.2.1.support.card ≤ n) :
      (seq n).val p = G p := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hu n (seq n) p hp hn).trans ih
  refine ⟨G, fun n => ⟨?_, fun p hp _ => (seq _).property.maps p hp le_rfl,
    fun p hp hz => (seq _).property.zero p hp hz, fun p hp ho => (seq _).property.one p hp ho⟩⟩
  intro s hs hn
  refine ((seq n).property.cont s hs hn).congr fun p hp => ?_
  exact (stable p (h.valid hs hp) _ ((Finset.card_le_card (mem_simplex.mp hp.2.2).2).trans hn)).symm

end Parametric

open Parametric

/-- A reverse system of closed parameter sets, each contained in the corresponding
contractible carrier, certifies that the composite is homotopic to the identity.
The support of `g x` must be labeled by a parameter set containing `x`. -/
theorem homotopic_comp [LocallyCompactSpace X] (D : Carrier K X)
    (f : C(K.Realization, X)) (hf : D.Carries f) (g : C(X, K.Realization))
    (U : Finset ι → Set X)
    (hmono : ∀ s ∈ K, ∀ t ∈ K, s ⊆ t → U t ⊆ U s)
    (hclosed : ∀ s ∈ K, IsClosed (U s)) (hsub : ∀ s ∈ K, U s ⊆ D.sets s)
    (hx : ∀ x, x ∈ U (g x).1.support) :
    (f.comp g).Homotopic (ContinuousMap.id X) := by
  have h : Data D U f := ⟨hf, hmono, hclosed, hsub⟩
  obtain ⟨G, hG⟩ := h.extend
  let r : I × X → Ambient K X := fun p => (p.2, p.1, g p.2)
  have hc : Continuous r :=
    continuous_snd.prodMk (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  have hcont : Continuous (G ∘ r) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨s, hs⟩ := Simplicial.eventually_support_subset_of_continuous g p.2
    have hloc := (continuous_snd.continuousAt (x := p)).eventually hs
    refine (((hG s.card).cont_on h s).comp hc.continuousOn
      (s := {z : I × X | (g z.2).1.support ⊆ s}) ?_).continuousAt hloc
    exact fun q hq => ⟨hx q.2, hq, Finset.card_le_card hq⟩
  refine ⟨⟨⟨G ∘ r, hcont⟩, ?_, ?_⟩⟩
  · intro x
    exact (hG 0).zero (r (0, x)) (hx x) rfl
  · intro x
    exact (hG 0).one (r (1, x)) (hx x) rfl

end GHSpheres.Katz.Carrier
