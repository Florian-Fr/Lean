module

public import TopComb.EquivariantHomotopy.RelativeHomotopySets.EquivalenceContraction
public import TopComb.GCW.WhiteheadSets

/-!
# Extending equivariant homotopy inverses

* `TopComb.exists_gMap_extension_of_equiv`, `TopComb.exists_gMap_extension_of_numerable`: relative
  lifting up to homotopy along a `G`-cofibration `A ⊆ X`, for a `G`-homotopy equivalence
  `p : Y → Z`, and for a `G`-map `p` which is an ordinary homotopy equivalence if `X ∖ A` is a
  numerable free `G`-space (T. tom Dieck, *Transformation Groups*, II(2.11), Exercise 4).
* `TopComb.exists_extension_gHomotopyInverse`: let `p : (X, A) → (Y, B)` be a `G`-map of pairs which
  is an ordinary homotopy equivalence `X → Y` and a `G`-homotopy equivalence `A → B`. If `X ∖ A` and
  `Y ∖ B` are numerable free, then a `G`-homotopy inverse of `p | A` extends to one of `p`
  (Exercise 5).
-/

public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u w

section Lifting

variable {G : Type w} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {A : Set X} {Y Z : Type*} [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] [ContinuousSMul G Z]

/-- **Relative lifting for equivariant homotopy equivalences.** Let `A ⊆ X` be a `G`-cofibration and
`p : Y → Z` a `G`-homotopy equivalence. Given a `G`-map `h : X → Z`, a `G`-map `f_A : A → Y` and a
`G`-homotopy `H_A : h | A ≃ p f_A`, there are a `G`-map `f : X → Y` extending `f_A` and a
`G`-homotopy `H : h ≃ p f` extending `H_A`. -/
theorem exists_gMap_extension_of_equiv (hcof : IsGCofibration G A) (p : GMap G Y Z)
    (hp : ∃ q : GMap G Z Y, IsGHomotopic G (q.1.comp p.1) (ContinuousMap.id Y) ∧
      IsGHomotopic G (p.1.comp q.1) (ContinuousMap.id Z)) (h : GMap G X Z) (fA : X → Y)
    (hfc : ContinuousOn fA A) (hfG : ∀ (g : G), ∀ a ∈ A, fA (g • a) = g • fA a) (HA : I × X → Z)
    (hHc : ContinuousOn HA (univ ×ˢ A))
    (hHG : ∀ (g : G) t, ∀ a ∈ A, HA (t, g • a) = g • HA (t, a)) (hH0 : ∀ a ∈ A, HA (0, a) = h.1 a)
    (hH1 : ∀ a ∈ A, HA (1, a) = p.1 (fA a)) :
    ∃ (f : GMap G X Y) (H : C(I × X, Z)), (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
      (∀ x, H (0, x) = h.1 x) ∧ (∀ x, H (1, x) = p.1 (f.1 x)) ∧ (∀ a ∈ A, f.1 a = fA a) ∧
      ∀ t, ∀ a ∈ A, H (t, a) = HA (t, a) := by
  obtain ⟨q, hqp, β, hβG, hβ0, hβ1⟩ := hp
  obtain ⟨α, hαG, hα0, hα1⟩ := hqp.symm
  obtain ⟨c⟩ := nonempty_liftContraction_of_equiv p.2 q.2 α hαG hα0 hα1 β hβG hβ0 hβ1
    (complementSub A hcof.2.1)
  obtain ⟨f, H, h1, h2, h3, h4, h5, h6⟩ :=
    c.exists_extension hcof h.1 h.2 fA hfc hfG HA hHc hHG hH0 hH1
  exact ⟨⟨f, h1⟩, H, h2, h3, h4, h5, h6⟩

/-- **Relative lifting over a numerable free complement.** Let `A ⊆ X` be a `G`-cofibration such
that `X ∖ A` is a numerable free `G`-space and let the `G`-map `p : Y → Z` be an ordinary homotopy
equivalence. Given a `G`-map `h : X → Z`, a `G`-map `f_A : A → Y` and a `G`-homotopy
`H_A : h | A ≃ p f_A`, there are a `G`-map `f : X → Y` extending `f_A` and a `G`-homotopy
`H : h ≃ p f` extending `H_A`. -/
theorem exists_gMap_extension_of_numerable [IsTopologicalGroup G] [ContinuousSMul G Y]
    (hcof : IsGCofibration G A)
    (hfree : MilnorJoin.IsNumerablePrincipal G (complementSub A hcof.2.1)) (p : GMap G Y Z)
    (hp : ∃ e : ContinuousMap.HomotopyEquiv Y Z, e.toFun = p.1) (h : GMap G X Z) (fA : X → Y)
    (hfc : ContinuousOn fA A) (hfG : ∀ (g : G), ∀ a ∈ A, fA (g • a) = g • fA a) (HA : I × X → Z)
    (hHc : ContinuousOn HA (univ ×ˢ A))
    (hHG : ∀ (g : G) t, ∀ a ∈ A, HA (t, g • a) = g • HA (t, a)) (hH0 : ∀ a ∈ A, HA (0, a) = h.1 a)
    (hH1 : ∀ a ∈ A, HA (1, a) = p.1 (fA a)) :
    ∃ (f : GMap G X Y) (H : C(I × X, Z)), (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧
      (∀ x, H (0, x) = h.1 x) ∧ (∀ x, H (1, x) = p.1 (f.1 x)) ∧ (∀ a ∈ A, f.1 a = fA a) ∧
      ∀ t, ∀ a ∈ A, H (t, a) = HA (t, a) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨p, hpG⟩ := p
  subst he
  obtain ⟨c⟩ := nonempty_liftContraction_of_numerable hfree e hpG
  obtain ⟨f, H, h1, h2, h3, h4, h5, h6⟩ :=
    c.exists_extension hcof h.1 h.2 fA hfc hfG HA hHc hHG hH0 hH1
  exact ⟨⟨f, h1⟩, H, h2, h3, h4, h5, h6⟩

end Lifting

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {A : Set X} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {B : Set Y}

/-- **Extension of equivariant homotopy inverses.** Let `p : (X, A) → (Y, B)` be a `G`-map of pairs,
`A ⊆ X` and `B ⊆ Y` `G`-cofibrations with numerable free complements, and let `p` be an ordinary
homotopy equivalence. Let `q_B : B → A` be a `G`-homotopy inverse of `p | A : A → B`, with a
`G`-homotopy `K_A : id ≃ q_B p` of `A` and a `G`-homotopy `H_B : id ≃ p q_B` of `B`. Then `q_B`
extends to a `G`-homotopy inverse `q` of `p` and `H_B` extends to a `G`-homotopy
`H : id ≃ p q`. -/
theorem exists_extension_gHomotopyInverse (hA : IsGCofibration G A) (hB : IsGCofibration G B)
    (hXA : MilnorJoin.IsNumerablePrincipal G (complementSub A hA.2.1))
    (hYB : MilnorJoin.IsNumerablePrincipal G (complementSub B hB.2.1)) (p : GMap G X Y)
    (hpAB : MapsTo p.1 A B) (hp : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = p.1)
    (qB : Y → X) (hqc : ContinuousOn qB B) (hqG : ∀ (g : G), ∀ b ∈ B, qB (g • b) = g • qB b)
    (KA : I × X → X) (hKc : ContinuousOn KA (univ ×ˢ A))
    (hKG : ∀ (g : G) t, ∀ a ∈ A, KA (t, g • a) = g • KA (t, a)) (hK0 : ∀ a ∈ A, KA (0, a) = a)
    (hK1 : ∀ a ∈ A, KA (1, a) = qB (p.1 a)) (HB : I × Y → Y) (hHc : ContinuousOn HB (univ ×ˢ B))
    (hHG : ∀ (g : G) t, ∀ b ∈ B, HB (t, g • b) = g • HB (t, b)) (hH0 : ∀ b ∈ B, HB (0, b) = b)
    (hH1 : ∀ b ∈ B, HB (1, b) = p.1 (qB b)) :
    ∃ (q : GMap G Y X) (H : C(I × Y, Y)), (∀ b ∈ B, q.1 b = qB b) ∧
      (∀ t, ∀ b ∈ B, H (t, b) = HB (t, b)) ∧ (∀ (g : G) t y, H (t, g • y) = g • H (t, y)) ∧
      (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) = p.1 (q.1 y)) ∧
      IsGHomotopic G (q.1.comp p.1) (ContinuousMap.id X) := by
  obtain ⟨q, H, hHG', hH0', hH1', hq, hH⟩ := exists_gMap_extension_of_numerable hB hYB p hp
    GMap.id qB hqc hqG HB hHc hHG hH0 hH1
  have hHq : IsGHomotopic G (ContinuousMap.id Y) (p.1.comp q.1) := ⟨H, hHG', hH0', hH1'⟩
  -- `q` is an ordinary homotopy equivalence
  have hqe : ∃ e : ContinuousMap.HomotopyEquiv Y X, e.toFun = q.1 := by
    obtain ⟨e, he⟩ := hp
    have h1 : (p.1.comp q.1).Homotopic (ContinuousMap.id Y) :=
      ⟨{ toFun := H, map_zero_left := hH0', map_one_left := hH1' }⟩ |> ContinuousMap.Homotopic.symm
    have h2 : q.1.Homotopic e.invFun := by
      have h3 := (ContinuousMap.Homotopic.refl e.invFun).comp h1
      have h4 := e.left_inv.comp (ContinuousMap.Homotopic.refl q.1)
      rw [he] at h4
      exact h4.symm.trans h3
    refine ⟨⟨q.1, p.1, h1, ?_⟩, rfl⟩
    rw [← he]
    exact (h2.comp (ContinuousMap.Homotopic.refl _)).trans e.left_inv
  obtain ⟨r, K, hKG', hK0', hK1', -, -⟩ := exists_gMap_extension_of_numerable hA hXA q hqe
    GMap.id p.1 p.1.continuous.continuousOn (fun g a _ ↦ p.2 g a) KA hKc hKG hK0
    fun a ha ↦ (hK1 a ha).trans (hq _ (hpAB ha)).symm
  have hKr : IsGHomotopic G (ContinuousMap.id X) (q.1.comp r.1) := ⟨K, hKG', hK0', hK1'⟩
  refine ⟨q, H, hq, hH, hHG', hH0', hH1', ?_⟩
  -- `p ≃ p q r ≃ r`, hence `q p ≃ q r ≃ id`
  have h1 : IsGHomotopic G p.1 (p.1.comp (q.1.comp r.1)) := hKr.comp_left p
  have h2 : IsGHomotopic G r.1 (p.1.comp (q.1.comp r.1)) := hHq.comp_right r
  exact ((h1.trans h2.symm).comp_left q).trans hKr.symm

end TopComb
