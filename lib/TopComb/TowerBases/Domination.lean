module

public import TopComb.TowerBases.Cover

/-!
# Comparison with any projective resolution

Between two partial resolutions, projectivity gives maps lifting the
identity in both directions. The composite differs from the identity by
a homotopy and a map to the last kernel. In a minimal resolution these
differences all lie in radicals.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

theorem preserves_rad (f : X ⟶ Y) (s : P) {x : X.obj s} (h : x ∈ rad X s) :
    (f.app s).hom x ∈ rad Y s := by
  have he : rad X s ≤ (rad Y s).comap (f.app s).hom := by
    refine rad_le.mpr fun t ht x => ?_
    rw [Submodule.mem_comap,app_structureMap]
    exact from_below ht _
  exact he h

/-- A morphism that is surjective modulo the radical is surjective. -/
theorem onto_mod [Finite P] (f : X ⟶ Y)
    (h : ∀ s (y : Y.obj s), ∃ x, (f.app s).hom x - y ∈ rad Y s) : Onto f := by
  refine onto_of_local f fun s => top_unique fun y _ => ?_
  obtain ⟨x,hx⟩ := h s y
  exact Submodule.mem_sup.mpr ⟨_,(rad Y s).neg_mem hx,_,⟨x,rfl⟩,
    by rw [neg_sub,sub_add_cancel]⟩

/-- Lift of the identity between two partial resolutions. -/
structure Over (R S : Resolution X) where
  /-- Map on generators. -/
  a : R.G ⟶ S.G
  /-- Map on relations. -/
  b : R.R ⟶ S.R
  /-- Map on second syzygies. -/
  c : R.RR ⟶ S.RR
  comm₀ : ∀ s x, (S.α.app s).hom ((a.app s).hom x) = (R.α.app s).hom x
  comm₁ : ∀ s x, (S.p.app s).hom ((b.app s).hom x) = (a.app s).hom ((R.p.app s).hom x)
  comm₂ : ∀ s x, (S.q.app s).hom ((c.app s).hom x) = (b.app s).hom ((R.q.app s).hom x)

theorem over (R S : Resolution X) : Nonempty (Over R S) := by
  obtain ⟨a,ha⟩ := R.graded.factor R.α S.α (fun s _ => S.onto s _)
  have hp (s) (x) : ((R.p ≫ a).app s).hom x ∈ LinearMap.range (S.p.app s).hom := by
    rw [S.first, LinearMap.mem_ker, comp_val, ha, R.first.zero]
  obtain ⟨b,hb⟩ := R.rel.factor _ S.p hp
  have hq (s) (x) : ((R.q ≫ b).app s).hom x ∈ LinearMap.range (S.q.app s).hom := by
    rw [S.second, LinearMap.mem_ker, comp_val, hb, comp_val, R.second.zero, map_zero]
  obtain ⟨c,hc⟩ := R.syz.factor _ S.q hq
  exact ⟨⟨a,b,c,ha,hb,hc⟩⟩

variable {R S T : Resolution X}

/-- Composition of lifts of the identity. -/
def Over.thenMap (U : Over R S) (W : Over S T) : Over R T :=
  ⟨U.a ≫ W.a,U.b ≫ W.b,U.c ≫ W.c,
    fun _ _ => by rw [comp_val,W.comm₀,U.comm₀],
    fun _ _ => by rw [comp_val,W.comm₁,U.comm₁,comp_val],
    fun _ _ => by rw [comp_val,W.comm₂,U.comm₂,comp_val]⟩

/-- A homotopy through term one, with error at term two in the kernel. -/
theorem homotopy (F : Over R R) :
    ∃ (u : R.G ⟶ R.R) (v : R.R ⟶ R.RR),
      (∀ s x, (R.p.app s).hom ((u.app s).hom x) = (F.a.app s).hom x - x) ∧
      (∀ s x, (R.q.app s).hom ((v.app s).hom x) =
        (F.b.app s).hom x - x - (u.app s).hom ((R.p.app s).hom x)) ∧
      ∀ s x, (F.c.app s).hom x - x - (v.app s).hom ((R.q.app s).hom x) ∈
        LinearMap.ker (R.q.app s).hom := by
  let f := F.a - 𝟙 R.G
  have hf (s) (x) : (f.app s).hom x ∈ LinearMap.range (R.p.app s).hom := by
    rw [R.first,LinearMap.mem_ker]
    change (R.α.app s).hom ((F.a.app s).hom x - x) = 0
    rw [map_sub,F.comm₀,sub_self]
  obtain ⟨u,hu⟩ := R.graded.factor _ R.p hf
  change ∀ s x, (R.p.app s).hom ((u.app s).hom x) = (F.a.app s).hom x - x at hu
  let g := F.b - 𝟙 R.R - R.p ≫ u
  have hg (s) (x) : (g.app s).hom x ∈ LinearMap.range (R.q.app s).hom := by
    rw [R.second,LinearMap.mem_ker]
    change (R.p.app s).hom
      ((F.b.app s).hom x - x - (u.app s).hom ((R.p.app s).hom x)) = 0
    rw [map_sub,map_sub,F.comm₁,hu,sub_self]
  obtain ⟨v,hv⟩ := R.rel.factor _ R.q hg
  change ∀ s x, (R.q.app s).hom ((v.app s).hom x) =
    (F.b.app s).hom x - x - (u.app s).hom ((R.p.app s).hom x) at hv
  refine ⟨u,v,hu,hv,fun s x => LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub,map_sub,F.comm₂,hv,R.second.zero,map_zero,sub_zero,sub_self]

end TopComb.TowerBases
