module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Order.SupClosed
public import TauCeti.Topology.OpenPartialHomeomorph.ChartOpens

@[expose] public section

/-!
# Mayer–Vietoris induction using directed open unions

Finite unions of an intersection-closed open basis suffice whenever a property
is preserved by directed unions. For charted spaces this argument applies first
inside one chart using convex opens and then to the opens contained in charts.
-/

open Set TopologicalSpace Metric

namespace TopComb

universe u v

/-- A property of a complete distributive lattice which passes to monotone suprema and satisfies
binary gluing holds below a point if an intersection-closed family below it generates that point. -/
private theorem property_of_sup_of_infClosed {α : Type u} [Order.Frame α]
    (P : α → Prop) {B : Set α} (hB : InfClosed B)
    (hbot : P ⊥) (hbase : ∀ V ∈ B, P V)
    (hjoin : ∀ V W, P V → P W → P (V ⊓ W) → P (V ⊔ W))
    (hdir : ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      {V : ι → α}, Monotone V → (∀ i, P (V i)) → P (iSup V)) :
    P (sSup B) := by
  classical
  let F (s : Finset B) : α := s.sup (fun V => V.val)
  have hF : Monotone F := fun _ _ hst => Finset.sup_mono hst
  have hcover : iSup F = sSup B := by
    apply le_antisymm
    · exact iSup_le (fun s => Finset.sup_le fun V _ => le_sSup V.property)
    · refine sSup_le fun V hVB => ?_
      exact (Finset.sup_singleton (f := fun x : B => x.val) (b := ⟨V, hVB⟩)).symm.le.trans
        (le_iSup F {⟨V, hVB⟩})
  rw [← hcover]
  refine hdir hF fun s => ?_
  have hs := TauCeti.finset_sup_of_inf_closed P hB hbot hbase hjoin
    (s.image (fun V : B => V.val)) (fun V hV => by
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
      exact W.property)
  simpa only [Finset.sup_image, Function.id_comp] using hs

/-- Mayer–Vietoris induction over an intersection-closed local basis inside a
specified open set. -/
theorem mayerVietoris_induction_le_of_monotone_iSup
    {M : Type u} [TopologicalSpace M] (P : Opens M → Prop) (B : Set (Opens M))
    (hB_inf : InfClosed B) (W : Opens M)
    (hB : ∀ {V : Opens M}, V ≤ W → ∀ x ∈ V, ∃ U ∈ B, x ∈ U ∧ U ≤ V)
    (hbot : P ⊥) (hbase : ∀ U ∈ B, P U)
    (hjoin : ∀ U V, U ≤ W → V ≤ W → P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hdir : ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      {V : ι → Opens M}, Monotone V → (∀ i, V i ≤ W) → (∀ i, P (V i)) → P (iSup V)) :
    ∀ V : Opens M, V ≤ W → P V := by
  intro V hVW
  let A : Set (Opens M) := {U | U ∈ B ∧ U ≤ V}
  have hA : InfClosed A := by
    intro U hU U' hU'
    exact ⟨hB_inf hU.1 hU'.1, inf_le_left.trans hU.2⟩
  have hcover : sSup A = V := by
    apply le_antisymm
    · exact sSup_le (fun U (hU : U ∈ A) => hU.2)
    · intro x hx
      obtain ⟨U, hUB, hxU, hUV⟩ := hB hVW x hx
      exact (le_sSup (show U ∈ A from ⟨hUB, hUV⟩)) hxU
  have hP : P (sSup A) := by
    -- Restrict the gluing hypotheses to opens below the source.
    let Q (U : Opens M) := U ≤ W ∧ P U
    have hQ : Q (sSup A) := property_of_sup_of_infClosed Q hA ⟨bot_le, hbot⟩
      (fun U hU => ⟨hU.2.trans hVW, hbase U hU.1⟩)
      (fun U U' hU hU' hI => ⟨sup_le hU.1 hU'.1,
        hjoin U U' hU.1 hU'.1 hU.2 hU'.2 hI.2⟩)
      (fun hm hU => ⟨iSup_le (fun i => (hU i).1),
        hdir hm (fun i => (hU i).1) (fun i => (hU i).2)⟩)
    exact hQ.2
  exact hcover ▸ hP

/-- In a single chart, convex opens in the target suffice for induction by binary gluing and
directed unions. -/
theorem mayerVietoris_induction_subset_source_of_monotone_iSup
    {M : Type u} [TopologicalSpace M]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph M E) (P : Opens M → Prop)
    (hbot : P ⊥)
    (hbase : ∀ C : Opens E, Convex ℝ (C : Set E) →
      (C : Set E) ⊆ e.target → P (e.symm.imageOpens C))
    (hjoin : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hdir : ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      {U : ι → Opens M}, Monotone U → (∀ i, P (U i)) → P (iSup U)) :
    ∀ U : Opens M, (U : Set M) ⊆ e.source → P U := by
  let B : Set (Opens M) := {U | ∃ C : Opens E, Convex ℝ (C : Set E) ∧
    (C : Set E) ⊆ e.target ∧ U = e.symm.imageOpens C}
  apply mayerVietoris_induction_le_of_monotone_iSup P B _ ⟨e.source, e.open_source⟩ _ hbot _
    (fun U V _ _ => hjoin U V) (fun hU _ => hdir hU)
  · rintro U ⟨C, hC, hCt, rfl⟩ V ⟨D, hD, _, rfl⟩
    refine ⟨C ⊓ D, hC.inter hD, inter_subset_left.trans hCt, ?_⟩
    apply Opens.ext
    simp only [Opens.coe_inf, OpenPartialHomeomorph.coe_imageOpens, preimage_inter]
    exact (inter_inter_distrib_left _ _ _).symm
  · intro V hVe x hxV
    have hxe : x ∈ e.source := hVe hxV
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (e.imageOpens V).isOpen (e x)
      (e.map_mem_imageOpens hxe hxV)
    let C : Opens E := ⟨ball (e x) r, isOpen_ball⟩
    refine ⟨e.symm.imageOpens C,
      ⟨C, convex_ball _ _, hball.trans e.imageOpens_subset_target, rfl⟩,
      e.symm.mem_imageOpens.mpr ⟨hxe, mem_ball_self hr⟩, ?_⟩
    intro y hy
    obtain ⟨hye, hyC⟩ := e.symm.mem_imageOpens.mp hy
    have hy' := (e.mem_imageOpens.mp (hball hyC)).2
    change e.symm (e y) ∈ V at hy'
    rwa [e.left_inv hye] at hy'
  · rintro _ ⟨C, hC, hCt, rfl⟩
    exact hbase C hC hCt

/-- Mayer–Vietoris induction from convex chart domains using directed unions. -/
theorem mayerVietoris_induction_chartAt_of_monotone_iSup
    {M : Type u} [TopologicalSpace M]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (P : Opens M → Prop) (hbot : P ⊥)
    (hbase : ∀ (x : M) (C : Opens E), Convex ℝ (C : Set E) →
      (C : Set E) ⊆ (chartAt E x).target → P ((chartAt E x).symm.imageOpens C))
    (hjoin : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hdir : ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      {U : ι → Opens M}, Monotone U → (∀ i, P (U i)) → P (iSup U)) :
    ∀ U : Opens M, P U := by
  let B : Set (Opens M) := {U | ∃ x : M, (U : Set M) ⊆ (chartAt E x).source}
  have hB : InfClosed B := by
    rintro U ⟨x, hU⟩ V _
    exact ⟨x, inter_subset_left.trans hU⟩
  have hP := mayerVietoris_induction_le_of_monotone_iSup P B hB
    ⊤ (fun _ x hx => ⟨_ ⊓ ⟨_, (chartAt E x).open_source⟩,
      ⟨x, inter_subset_right⟩, ⟨hx, mem_chart_source E x⟩, inf_le_left⟩) hbot
    (fun U hU => by
      obtain ⟨x, hxU⟩ := hU
      exact mayerVietoris_induction_subset_source_of_monotone_iSup (chartAt E x) P
        hbot (hbase x) hjoin hdir U hxU)
    (fun U V _ _ => hjoin U V) (fun hU _ => hdir hU)
  exact fun U => hP U le_top

end TopComb
