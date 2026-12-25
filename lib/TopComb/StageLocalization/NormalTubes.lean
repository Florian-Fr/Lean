module

public import TopComb.StageLocalization.StageChern

/-!
# Normal bundles in the fixed sets of subgroups

Let the circle act trivially on `F`, and let `τ` be an equivariant tube of `F` in the circle space
`Y`. For a subgroup `H` of the circle let `B` be the fixed set `Y^H`, or the union of some of its
components, with `F ⊆ B`. Then the vectors of the tube that are fixed by `H` form a tube of `F` in
`B`. If the normal bundle of `F` in `Y` is the sum of complex vector bundles `ν_j` of the weights
`k_j`, then the normal bundle of `F` in `B` is the sum of the `ν_j` for which `H` acts trivially by
the weight `k_j`. For a subgroup of order `r` these are the `j` with `r ∣ k_j`. The Euler class of
`F` in `Y` is the product of the Euler class of `F` in `B` and the factors of the other `ν_j`.

* `TopComb.StageLocalization.EquivariantTube.fixedTube`: the tube of `F` in `B`;
* `TopComb.StageLocalization.EquivariantTube.embed_mem_iff`: the vectors in `B`, for a union of
  components of the fixed set;
* `TopComb.StageLocalization.WeightModel.fixedModel`: the splitting of the normal bundle of `F` in
  `B`;
* `TopComb.StageLocalization.forall_pow_eq_one_iff`: the weights for a finite subgroup;
* `TopComb.StageLocalization.WeightModel.evenClass_euler_thom`: the Euler class of a tube;
* `TopComb.StageLocalization.WeightModel.evenClass_euler_eq_mul`: the factorization.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Topology CategoryTheory

namespace TopComb.StageLocalization

open ComplexProjectionBundle

variable {Y F : Type} [TopologicalSpace Y] [MulAction Circle Y] [TopologicalSpace F]
  [MulAction Circle F]

namespace EquivariantTube

variable (τ : EquivariantTube Y F) {H : Subgroup Circle} {B : SubMulAction Circle Y}

/-- **The tube in a fixed set.** Let `H` be a subgroup of the circle, `F` a space with trivial
action, and `B` an invariant subspace of `Y` such that a vector of the tube `τ` of `F` in `Y` lies
in `B` exactly if it is fixed by `H`. The fixed vectors form a tube of `F` in `B`. -/
def fixedTube (hF : ∀ (g : Circle) (x : F), g • x = x)
    (hB : ∀ p, τ.embed p ∈ B ↔ ∀ g ∈ H, g • p = p) : EquivariantTube B F := by
  have hz (x : F) : τ.embed (τ.zero x) ∈ B :=
    (hB _).2 fun g _ ↦ (τ.zero_smul g x).symm.trans (congrArg _ (hF g x))
  let act : MulAction Circle {p : τ.Total // τ.embed p ∈ B} :=
    { smul := fun g p ↦ ⟨g • p.1, by rw [τ.embed_smul]; exact B.smul_mem g p.2⟩
      one_smul := fun p ↦ Subtype.ext (one_smul _ p.1)
      mul_smul := fun g h p ↦ Subtype.ext (mul_smul g h p.1) }
  have hc : (⟨fun x ↦ ⟨τ.zero (τ.proj x.1), hz _⟩, by fun_prop⟩ :
      C({p : τ.Total // τ.embed p ∈ B}, {p : τ.Total // τ.embed p ∈ B})).HomotopicWith
        (ContinuousMap.id _) fun p ↦ ∀ (g : Circle) x, p (g • x) = g • p x := by
    obtain ⟨h⟩ := τ.homotopicWith
    exact ⟨{
      toFun := fun z ↦ ⟨h (z.1, z.2.1), (hB _).2 fun g hg ↦ (h.prop' z.1 g z.2.1).symm.trans
        (congrArg (fun p ↦ h (z.1, p)) ((hB _).1 z.2.2 g hg))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun p ↦ Subtype.ext (h.map_zero_left p.1)
      map_one_left := fun p ↦ Subtype.ext (h.map_one_left p.1)
      prop' := fun t g p ↦ Subtype.ext (h.prop' t g p.1) }⟩
  exact
  { Total := {p : τ.Total // τ.embed p ∈ B}
    proj := τ.proj.comp ⟨Subtype.val, continuous_subtype_val⟩
    zero := ⟨fun x ↦ ⟨τ.zero x, hz x⟩, by fun_prop⟩
    proj_zero := τ.proj_zero
    homotopic := hc.elim fun h ↦ ⟨h.toHomotopy⟩
    embed := ⟨fun p ↦ ⟨τ.embed p.1, p.2⟩, by fun_prop⟩
    isOpenEmbedding := τ.isOpenEmbedding.restrictPreimage (B : Set Y)
    isClosed_range := by
      have e : range (fun x ↦ (⟨τ.embed (τ.zero x), hz x⟩ : B)) =
          Subtype.val ⁻¹' range (τ.embed.comp τ.zero) := by
        ext y
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
      exact e ▸ τ.isClosed_range.preimage continuous_subtype_val
    action := act
    continuousConstSMul := ⟨fun g ↦ ((continuous_const_smul g).comp
      continuous_subtype_val).subtype_mk _⟩
    proj_smul := fun g p ↦ τ.proj_smul g p.1
    zero_smul := fun g x ↦ Subtype.ext (τ.zero_smul g x)
    embed_smul := fun g p ↦ Subtype.ext (τ.embed_smul g p.1)
    homotopicWith := hc }

/-- The inclusion of `F` in `B` is the inclusion in `Y`. -/
theorem fixedTube_core (hF : ∀ (g : Circle) (x : F), g • x = x)
    (hB : ∀ p, τ.embed p ∈ B ↔ ∀ g ∈ H, g • p = p) (x : F) :
    ((τ.fixedTube hF hB).core x : Y) = τ.core x := rfl

/-- **The vectors in a union of components of a fixed set.** Let the fixed set `Y^H` be the union of
the disjoint closed sets `B` and `C`, and let `F ⊆ B`. A vector of the tube of `F` in `Y` lies in
`B` exactly if it is fixed by `H`. -/
theorem embed_mem_iff {C : Set Y} (hBc : IsClosed (B : Set Y)) (hC : IsClosed C)
    (hd : Disjoint (B : Set Y) C) (hBC : (B : Set Y) ∪ C = {y | ∀ g ∈ H, g • y = y})
    (hB : ∀ x, τ.core x ∈ B) (p : τ.Total) : τ.embed p ∈ B ↔ ∀ g ∈ H, g • p = p := by
  refine ⟨fun h g hg ↦ τ.isOpenEmbedding.injective ((τ.embed_smul g p).trans ?_), fun h ↦ ?_⟩
  · exact (hBC.le (.inl h)) g hg
  · obtain ⟨h'⟩ := τ.homotopicWith
    have hc : Continuous fun t : unitInterval ↦ τ.embed (h' (t, p)) := by fun_prop
    have hf (t : unitInterval) : τ.embed (h' (t, p)) ∈ (B : Set Y) ∪ C := by
      rw [hBC]
      intro g hg
      rw [← τ.embed_smul]
      exact congrArg τ.embed ((h'.prop' t g p).symm.trans
        (congrArg (fun p ↦ h' (t, p)) (h g hg)))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hc) _ _ hBc hC
      (range_subset_iff.2 hf) (by rw [hd.inter_eq, inter_empty]) with key | key
    · have : τ.embed (h' (1, p)) ∈ (B : Set Y) := key ⟨1, rfl⟩
      rwa [show h' (1, p) = p from h'.map_one_left p] at this
    · have : τ.embed (h' (0, p)) ∈ C := key ⟨0, rfl⟩
      rw [show h' (0, p) = τ.zero (τ.proj p) from h'.map_zero_left p] at this
      exact absurd this (disjoint_left.1 hd (hB _))

end EquivariantTube

/-- **The weights of a finite subgroup.** A subgroup of order `r` of the circle acts trivially by
the weight `k` exactly if `r` divides `k`. -/
theorem forall_pow_eq_one_iff (H : Subgroup Circle) [Finite H] (k : ℕ) :
    (∀ g ∈ H, g ^ k = 1) ↔ Nat.card H ∣ k := by
  have : IsCyclic H := isCyclic_of_injective_ringHom
    (Circle.coeHom.comp H.subtype) (Circle.coe_injective.comp Subtype.val_injective)
  rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
  exact ⟨fun h g ↦ Subtype.ext (h g g.2), fun h g hg ↦ congrArg Subtype.val (h ⟨g, hg⟩)⟩

namespace WeightModel

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {τ : EquivariantTube Y F}
  {k : ι → ℕ} {ν : ι → ComplexProjectionBundle F V} (T : WeightModel τ k ν)
  (hF : ∀ (g : Circle) (x : F), g • x = x)

/-- **The normal bundle in a fixed set.** If the normal bundle of `F` in `Y` is the sum of the
bundles `ν_j` of the weights `k_j`, then the normal bundle of `F` in the fixed set of `H` is the sum
of the `ν_j` for which `H` acts trivially by the weight `k_j`. -/
def fixedModel {H : Subgroup Circle} {B : SubMulAction Circle Y}
    (hB : ∀ p, τ.embed p ∈ B ↔ ∀ g ∈ H, g • p = p) :
    WeightModel (τ.fixedTube hF hB) (fun j : {j // ∀ g ∈ H, g ^ k j = 1} ↦ k j) fun j ↦ ν j where
  map j := (T.map j).comp ⟨Subtype.val, continuous_subtype_val⟩
  map_mem j p := T.map_mem j p.1
  map_smul j g p := T.map_smul j g p.1
  map_zero j x := T.map_zero j x
  existsUnique x w hw := by
    classical
    let w' (j : ι) : V := if h : ∀ g ∈ H, g ^ k j = 1 then w ⟨j, h⟩ else 0
    have hw' (j) : w' j ∈ (ν j).fiber x := by
      by_cases h : ∀ g ∈ H, g ^ k j = 1
      · rw [show w' j = _ from dite_eq_left h]
        exact hw ⟨j, h⟩
      · rw [show w' j = _ from dite_eq_right h]
        exact ((ν j).fiber x).zero_mem
    obtain ⟨p, ⟨hp, hpw⟩, hu⟩ := T.existsUnique x w' hw'
    have hfix : τ.embed p ∈ B := (hB p).2 fun g hg ↦
      hu _ ⟨(τ.proj_smul g p).trans ((hF g _).trans hp), fun j ↦ by
        rw [T.map_smul, hpw]
        by_cases h : ∀ g ∈ H, g ^ k j = 1
        · rw [h g hg, Circle.coe_one, one_smul]
        · rw [show w' j = _ from dite_eq_right h, smul_zero]⟩
    refine ⟨⟨p, hfix⟩, ⟨hp, fun j ↦ (hpw j).trans (dite_eq_left j.2)⟩, fun q ⟨hq, hqw⟩ ↦
      Subtype.ext (hu _ ⟨hq, fun j ↦ ?_⟩)⟩
    by_cases h : ∀ g ∈ H, g ^ k j = 1
    · exact (hqw ⟨j, h⟩).trans (show w' j = _ from dite_eq_left h).symm
    · rw [show w' j = _ from dite_eq_right h]
      obtain ⟨g, hg, hgk⟩ : ∃ g ∈ H, g ^ k j ≠ 1 := by simpa using h
      have h₁ := T.map_smul j g q.1
      rw [(hB q.1).1 q.2 g hg] at h₁
      refine (smul_eq_zero.1 ((sub_smul _ (1 : ℂ) _).trans (sub_eq_zero.2 (h₁.symm.trans
        (one_smul ℂ _).symm)))).resolve_left fun h₂ ↦ hgk (Circle.coe_injective ?_)
      exact (sub_eq_zero.1 h₂).trans Circle.coe_one.symm

variable [FiniteDimensional ℂ V] [Fintype ι] {r : ι → ℕ} (hr : ∀ j, (ν j).HasRank (r j)) (N : ℕ)
  (K : Type) [CommRing K]

/-- The factor `C_{ν_j}(k_j u)` of the Euler class. -/
def eulerFactor (k : ι → ℕ) (j : ι) : EvenCohomology K (TopCat.of (Stage (ScalarSphere N) F)) :=
  ((hr j).chernPoly K).eval₂ (stageCoeff hF K N) (k j • evenClass even_two (stageUnit F N K))

variable [ContinuousConstSMul Circle Y]

/-- **The Euler class of a tube** whose normal bundle is the sum of the bundles `ν_j` of the weights
`k_j` is `∏_j C_{ν_j}(k_j u)`. -/
theorem evenClass_euler_thom : evenClass (even_two_mul (∑ j, r j))
    (Tube.euler (T.thom hF N (hasRank_stageBundle hF hr k N) K)) =
      ∏ j, eulerFactor hF hr N K k j := by
  rw [euler_thom]
  exact evenChern_stageBundle hF K hr k N

/-- **The Euler classes of a flag** `F ⊆ B ⊆ Y`, where `B` is the fixed set of a subgroup `H` of the
circle: the Euler class of `F` in `Y` is the product of the Euler class of `F` in `B` and of the
factors `C_{ν_j}(k_j u)` for the `ν_j` on which `H` does not act trivially. -/
theorem evenClass_euler_eq_mul {H : Subgroup Circle} {B : SubMulAction Circle Y}
    (hB : ∀ p, τ.embed p ∈ B ↔ ∀ g ∈ H, g • p = p) [DecidablePred fun j ↦ ∀ g ∈ H, g ^ k j = 1] :
    have : ContinuousConstSMul Circle B := ⟨fun g ↦ ((continuous_const_smul g).comp
      continuous_subtype_val).subtype_mk _⟩
    evenClass (even_two_mul (∑ j, r j))
      (Tube.euler (T.thom hF N (hasRank_stageBundle hF hr k N) K)) =
        evenClass (even_two_mul (∑ j : {j // ∀ g ∈ H, g ^ k j = 1}, r j))
          (Tube.euler ((T.fixedModel hF hB).thom hF N
            (hasRank_stageBundle hF
              (fun j : {j // ∀ g ∈ H, g ^ k j = 1} ↦ hr j) (fun j ↦ k j) N) K)) *
          ∏ j : {j // ¬ ∀ g ∈ H, g ^ k j = 1}, eulerFactor hF hr N K k j := by
  intro _
  rw [T.evenClass_euler_thom hF hr N K, (T.fixedModel hF hB).evenClass_euler_thom hF
    (fun j ↦ hr j) N K]
  exact (Fintype.prod_subtype_mul_prod_subtype _ _).symm

end WeightModel

end TopComb.StageLocalization
