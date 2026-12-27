module

public import TopComb.EquivariantGoreskyMacPherson.Components
public import TopComb.EquivariantGoreskyMacPherson.DualityEquivariance
public import TopComb.Arrangement.ChainConeCohomology

/-!
# The component at the smallest flat

Let `W` be a system of subspaces of `V`, indexed by a finite lattice `L` with `W ⊥ = 0` and
`W ⊤ = V`. The *cone* `bottomCone L` consists of the functions `s ≥ 0` on `L ∖ {⊥}` with support a
chain and with sum at most `1`. The vectors `u a ∈ W a` of the system define a map
`coneMap : bottomCone L → V⁺`, `s ↦ (∑ s a • u a) / (1 - ∑ s a)`, and it induces an isomorphism from
the submodule `flatKernel ⊥` of `Ȟⁿ(V⁺, U⁺; M)` to the cohomology of `bottomCone L` relative to
its boundary (`TopComb.FlatSystem.bijective_conePull_flatKernel`).

This isomorphism does not depend on the vectors `u a` (`TopComb.FlatSystem.conePull_withVector`).
Hence it is compatible with every linear automorphism `g` of `V` and every order automorphism `γ`
of `L` with `g (W a) = W (γ a)` (`TopComb.FlatSystem.conePull_linear`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb

open FlatSystem

section Cone

variable (L : Type) [Lattice L] [BoundedOrder L] [Fintype L]

/-- The functions `s ≥ 0` on `L` whose support is a chain of elements different from `⊥`, with sum
at most `1`. -/
def bottomCone : Set (L → ℝ) :=
  {s | (∀ a, 0 ≤ s a) ∧ (∀ a, s a ≠ 0 → ⊥ < a) ∧ (∀ a b, s a ≠ 0 → s b ≠ 0 → a ≤ b ∨ b ≤ a) ∧
    ∑ a, s a ≤ 1}

variable {L}

theorem continuous_cone_apply (a : L) : Continuous fun s : bottomCone L => s.1 a :=
  (continuous_apply a).comp continuous_subtype_val

theorem continuous_cone_sum : Continuous fun s : bottomCone L => ∑ a : L, s.1 a :=
  continuous_finsetSum _ fun a _ => continuous_cone_apply (L := L) a

/-- The points of the cone of sum `1`, and the points with support in `G` if `⊥ ∈ G`. -/
def bottomPart (G : Set L) : Set (bottomCone L) :=
  {s | ∑ a : L, s.1 a = 1 ∨ ⊥ ∈ G ∧ ∀ a, s.1 a ≠ 0 → a ∈ G}

theorem bottomPart_mono {G G' : Set L} (h : G ⊆ G') : bottomPart G ⊆ bottomPart G' :=
  fun _ hp => hp.imp id fun hp => ⟨h hp.1, fun a ha => h (hp.2 a ha)⟩

theorem isClosed_bottomPart (G : Set L) : IsClosed (bottomPart G) := by
  have hc := continuous_cone_apply (L := L)
  have h₁ : IsClosed {s : bottomCone L | ∑ a : L, s.1 a = 1} :=
    isClosed_eq (continuous_cone_sum (L := L)) continuous_const
  refine h₁.union (s₂ := {s : bottomCone L | ⊥ ∈ G ∧ ∀ a, s.1 a ≠ 0 → a ∈ G}) ?_
  by_cases h : ⊥ ∈ G
  · have : {s : bottomCone L | ⊥ ∈ G ∧ ∀ a, s.1 a ≠ 0 → a ∈ G} = ⋂ a ∈ Gᶜ, {s | s.1 a = 0} := by
      ext s
      simp only [mem_ofPred_eq, h, true_and, mem_iInter, mem_compl_iff]
      exact forall_congr' fun a => not_imp_comm
    exact this ▸ isClosed_biInter fun a _ => isClosed_eq (hc a) continuous_const
  · have : {s : bottomCone L | ⊥ ∈ G ∧ ∀ a, s.1 a ≠ 0 → a ∈ G} = ∅ :=
      eq_empty_of_forall_notMem fun s hs => h hs.1
    exact this ▸ isClosed_empty

instance : CompactSpace (bottomCone L) := by
  have h : bottomCone L = coneBall L ∩ {s | s ⊥ = 0} := by
    ext s
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨⟨h₁, h₃⟩, h₄⟩, by_contra fun h => (h₂ ⊥ h).false⟩
    · rintro ⟨⟨⟨h₁, h₃⟩, h₄⟩, h₅⟩
      exact ⟨h₁, fun a ha => bot_lt_iff_ne_bot.2 fun h => ha (h ▸ h₅), h₃, h₄⟩
  rw [h]
  exact isCompact_iff_compactSpace.1 ((isCompact_iff_compactSpace.2 inferInstance).inter_right
    (isClosed_eq (continuous_apply _) continuous_const))

/-- The action of an order automorphism on the cone. -/
def coneOrderMap (γ : L ≃o L) : C(bottomCone L, bottomCone L) :=
  ⟨fun s => ⟨fun a => s.1 (γ.symm a), fun a => s.2.1 _, fun a ha => by
      have := s.2.2.1 _ ha
      rwa [← γ.symm.map_bot, γ.symm.lt_iff_lt] at this,
    fun a b ha hb => (s.2.2.2.1 _ _ ha hb).imp γ.symm.le_iff_le.1 γ.symm.le_iff_le.1,
    (Equiv.sum_comp γ.symm.toEquiv s.1).trans_le s.2.2.2.2⟩,
    Continuous.subtype_mk (continuous_pi fun a => continuous_cone_apply (γ.symm a)) _⟩

theorem mapsTo_coneOrderMap (γ : L ≃o L) :
    MapsTo (coneOrderMap γ) (bottomPart (belowSet ⊥)) (bottomPart (belowSet ⊥)) := by
  rintro s (h | ⟨h₁, h₂⟩)
  · exact Or.inl ((Equiv.sum_comp γ.symm.toEquiv s.1).trans h)
  · refine Or.inr ⟨h₁, fun a ha => ?_⟩
    obtain ⟨b, -, hb, hab⟩ := h₂ _ ha
    refine ⟨γ b, bot_le, ?_, (γ.symm_apply_le).1 hab⟩
    rwa [← γ.map_top, γ.lt_iff_lt]

end Cone

namespace FlatSystem

open Cech EquivariantGM

variable {L V : Type} [Lattice L] [BoundedOrder L] [Fintype L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] (A : FlatSystem L V)

/-- The system with the same subspaces and other vectors. -/
@[simps]
def withVector (u : L → V) (h₁ : ∀ a, u a ∈ A.space a) (h₂ : ∀ {a b}, b < a → u a ∉ A.space b) :
    FlatSystem L V where
  space := A.space
  mono := A.mono
  exists_mem_inf := A.exists_mem_inf
  vector := u
  vector_mem := h₁
  vector_notMem := h₂

/-- The points of the cone in the piece of the model over `⊥`. -/
def coneToFibre [TopologicalSpace L] : C(bottomCone L, A.fibre ⊥) :=
  ⟨fun s => ⟨⟨(⊥, 0, s.1), ⟨zero_mem _, s.2.1, s.2.2.1, s.2.2.2.1⟩, by
    simpa [size] using s.2.2.2.2⟩, rfl⟩, by fun_prop⟩

theorem coneToFibre_mem_part [TopologicalSpace L] {G : Set L} {s : bottomCone L} :
    (A.coneToFibre s).1 ∈ A.part G ↔ s ∈ bottomPart G := by
  refine or_congr (Eq.congr_left ?_) Iff.rfl
  change ‖(0 : V)‖ + ∑ a, s.1 a = _
  rw [norm_zero, zero_add]

variable [FiniteDimensional ℝ V] [TopologicalSpace L]

/-- **The cone map** `s ↦ (∑ s a • u a) / (1 - ∑ s a)` to the one-point compactification. -/
def coneMap : C(bottomCone L, OnePoint V) := (A.fibreMap ⊥).comp A.coneToFibre

theorem coneMap_of_eq {s : bottomCone L} (h : ∑ a, s.1 a = 1) : A.coneMap s = ∞ := by
  refine A.toOnePoint_of_eq ?_
  change ‖(0 : V)‖ + ∑ a, s.1 a = 1
  rw [norm_zero, zero_add, h]

theorem coneMap_of_ne {s : bottomCone L} (h : ∑ a, s.1 a ≠ 1) :
    A.coneMap s = ((1 - ∑ a, s.1 a)⁻¹ • ∑ a, s.1 a • A.vector a : V) := by
  have e : size (A.coneToFibre s).1.1 = ∑ a, s.1 a := by
    change ‖(0 : V)‖ + ∑ a, s.1 a = _
    rw [norm_zero, zero_add]
  refine (A.toOnePoint_of_ne (by rwa [e])).trans ?_
  rw [e]
  change (((1 - ∑ a, s.1 a)⁻¹ • (0 + ∑ a, s.1 a • A.vector a) : V) : OnePoint V) = _
  rw [zero_add]

theorem mapsTo_coneMap (G : Set L) : MapsTo A.coneMap (bottomPart G) (A.unionPart G) :=
  fun _ hs => A.mapsTo_part G (A.coneToFibre_mem_part.2 hs)

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)

variable [DiscreteTopology L]

/-- The cohomology of the cone relative to its boundary. -/
abbrev ConeClasses (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] : ModuleCat.{0} R :=
  cohomology PUnit.{1} (bottomCone L) (bottomPart (belowSet (⊥ : L))) M n

/-- The pullback along the cone map. -/
def conePull : A.PairClasses M n (belowSet ⊥) →ₗ[R] ConeClasses M n L :=
  pairPull M n A.coneMap (A.mapsTo_coneMap _)

/-- **The component at the smallest flat**: for `W ⊥ = 0` and `W ⊤ = V` the pullback along the cone
map is bijective from the classes concentrated at `⊥` to the cohomology of the cone relative to its
boundary. -/
theorem bijective_conePull_flatKernel (hbot : A.space ⊥ = ⊥) (htop : A.space ⊤ = ⊤) :
    Function.Bijective ((A.conePull M n).comp (A.flatKernel M n ⊥).subtype) := by
  let r : C(A.fibre (⊥ : L), bottomCone L) :=
    ⟨fun p => ⟨p.1.1.2.2, p.1.2.1.nonneg, fun a ha => p.2 ▸ p.1.2.1.lt a ha, p.1.2.1.chain, by
      have h₁ : ‖p.1.1.2.1‖ + ∑ a, p.1.1.2.2 a ≤ 1 := p.1.2.2
      have := norm_nonneg p.1.1.2.1
      linarith⟩, by fun_prop⟩
  let e : bottomCone L ≃ₜ A.fibre ⊥ :=
    { toFun := A.coneToFibre
      invFun := r
      left_inv := fun s => rfl
      right_inv := by
        rintro ⟨⟨⟨x, v, s⟩, hp⟩, hx⟩
        obtain rfl : x = ⊥ := hx
        have hv : v ∈ A.space ⊥ := hp.1.mem
        rw [hbot, Submodule.mem_bot] at hv
        subst hv
        rfl
      continuous_toFun := A.coneToFibre.continuous
      continuous_invFun := r.continuous }
  have h₁ : MapsTo e (bottomPart (belowSet ⊥)) (Subtype.val ⁻¹' A.part (belowSet ⊥)) :=
    fun s hs => A.coneToFibre_mem_part.2 hs
  have h₂ : MapsTo e.symm (Subtype.val ⁻¹' A.part (belowSet ⊥)) (bottomPart (belowSet ⊥)) := by
    intro p hp
    refine A.coneToFibre_mem_part.1 ?_
    have : A.coneToFibre (e.symm p) = p := e.apply_symm_apply p
    rwa [this]
  have key : ∀ w, pairPull M n (e : C(_, _)) h₁ (A.component M n (belowSet ⊥) ⊥ w) =
      A.conePull M n w := fun w => pairPull_pairPull (fun _ => rfl) _ _ _ w
  have h₃ := (bijective_pairPull_homeomorph (M := M) (n := n) e h₁ h₂).comp
    (A.bijective_component_flatKernel (M := M) (n := n) htop ⊥)
  exact (funext fun w => (key w.1).symm : ⇑((A.conePull M n).comp (A.flatKernel M n ⊥).subtype) =
    _) ▸ h₃

variable {M n}

omit [DiscreteTopology L] in
/-- One vector of the system can be changed. -/
theorem conePull_withVector_of_eqOn (u u' : L → V) (h₁ : ∀ a, u a ∈ A.space a)
    (h₂ : ∀ {a b}, b < a → u a ∉ A.space b) (h₁' : ∀ a, u' a ∈ A.space a)
    (h₂' : ∀ {a b}, b < a → u' a ∉ A.space b) (a : L) (h : ∀ b, b ≠ a → u b = u' b)
    {w : A.PairClasses M n (belowSet ⊥)} (hw : w ∈ A.flatKernel M n ⊥) :
    (A.withVector u h₁ h₂).conePull M n w = (A.withVector u' h₁' h₂').conePull M n w := by
  have hN : ∀ s : bottomCone L, s.1 a = 0 →
      (A.withVector u h₁ h₂).coneMap s = (A.withVector u' h₁' h₂').coneMap s := fun s hs => by
    by_cases h1 : ∑ b, s.1 b = 1
    · rw [coneMap_of_eq _ h1, coneMap_of_eq _ h1]
    · rw [coneMap_of_ne _ h1, coneMap_of_ne _ h1]
      congr 3 with b
      by_cases hb : b = a
      · rw [hb, hs, zero_smul, zero_smul]
      · exact congrArg _ (h b hb)
  by_cases ha : a = ⊥
  · have e : (A.withVector u h₁ h₂).coneMap = (A.withVector u' h₁' h₂').coneMap :=
      ContinuousMap.ext fun s => hN s (by_contra fun hs => (s.2.2.1 a hs).ne' ha)
    unfold conePull
    simp only [e]
    rfl
  · have ha' : ⊥ < a := bot_lt_iff_ne_bot.2 ha
    refine pairPull_eq_of_eqOn (D := bottomPart (belowSet a)) (N := {s | s.1 a = 0}) _ _
      (A.unionPart_mono (belowSet_anti (bot_le (a := a)))) (isClosed_bottomPart _)
      (isClosed_eq (continuous_cone_apply a) continuous_const) (isClosed_bottomPart _)
      (bottomPart_mono (belowSet_anti bot_le)) (fun s hs => ?_) _ _
      ((A.withVector u h₁ h₂).mapsTo_coneMap _) ((A.withVector u' h₁' h₂').mapsTo_coneMap _)
      (fun s hs => hN s hs) w (A.mem_flatKernel.1 hw a ha')
    by_cases hsa : s.1 a = 0
    · exact Or.inr hsa
    refine Or.inl (hs.imp_right fun ⟨h₃, h₄⟩ => ?_)
    obtain ⟨c, hc, -, hmax⟩ := (A.coneToFibre s).1.2.1.exists_max
    have hac : a ≤ c := hmax a hsa
    have hct : c < ⊤ := by
      rcases hc with hc | hc
      · exact absurd (hac.trans (le_of_eq hc)) ha'.not_ge
      · obtain ⟨b, -, hb, hcb⟩ := h₄ c hc
        exact hcb.trans_lt hb
    exact ⟨⟨c, hac, hct, bot_le⟩, fun b hb => ⟨c, hac, hct, hmax b hb⟩⟩

omit [DiscreteTopology L] in
/-- **The isomorphism with the cohomology of the cone does not depend on the vectors**: on the
classes concentrated at `⊥`, the pullbacks along the cone maps for two families of vectors
agree. -/
theorem conePull_withVector (u : L → V) (h₁ : ∀ a, u a ∈ A.space a)
    (h₂ : ∀ {a b}, b < a → u a ∉ A.space b) {w : A.PairClasses M n (belowSet ⊥)}
    (hw : w ∈ A.flatKernel M n ⊥) :
    (A.withVector u h₁ h₂).conePull M n w = A.conePull M n w := by
  classical
  suffices H : ∀ (S : Finset L) (u : L → V) (h₁ : ∀ a, u a ∈ A.space a)
      (h₂ : ∀ {a b}, b < a → u a ∉ A.space b), (∀ a ∉ S, u a = A.vector a) →
      (A.withVector u h₁ h₂).conePull M n w = A.conePull M n w from
    H Finset.univ u h₁ h₂ fun a ha => absurd (Finset.mem_univ a) ha
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro u h₁ h₂ h
    obtain rfl : u = A.vector := funext fun a => h a (Finset.notMem_empty a)
    rfl
  | insert a S ha ih =>
    intro u h₁ h₂ h
    have h₁' : ∀ b, Function.update u a (A.vector a) b ∈ A.space b := fun b => by
      by_cases hb : b = a
      · subst hb
        rw [Function.update_self]
        exact A.vector_mem b
      · rw [Function.update_of_ne hb]
        exact h₁ b
    have h₂' : ∀ {b c}, c < b → Function.update u a (A.vector a) b ∉ A.space c := fun {b c} hc => by
      by_cases hb : b = a
      · subst hb
        rw [Function.update_self]
        exact A.vector_notMem hc
      · rw [Function.update_of_ne hb]
        exact h₂ hc
    refine (A.conePull_withVector_of_eqOn u _ h₁ h₂ h₁' h₂' a
      (fun b hb => (Function.update_of_ne hb _ _).symm) hw).trans (ih _ h₁' h₂' fun b hb => ?_)
    by_cases hba : b = a
    · subst hba
      rw [Function.update_self]
    · rw [Function.update_of_ne hba]
      exact h b fun hb' => (Finset.mem_insert.1 hb').elim hba hb

/-! ### Linear automorphisms -/

section Linear

variable (γ : L ≃o L) (g : V ≃L[ℝ] V)

omit [TopologicalSpace L] [DiscreteTopology L] [Fintype L] [FiniteDimensional ℝ V] in
variable {A γ g} in
/-- A linear automorphism that permutes the subspaces permutes the unions `U_x`. -/
theorem mapsTo_onePointLinear_belowSet (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a)) {x y : L}
    (h : γ x = y) :
    MapsTo (onePointLinear g) (A.unionPart (belowSet x)) (A.unionPart (belowSet y)) := by
  subst h
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact A.infty_mem_unionPart _
  | coe v =>
    obtain ⟨a, ⟨b, h₁, h₂, h₃⟩, hv⟩ := A.coe_mem_unionPart.1 hz
    refine (A.coe_mem_unionPart (v := g v)).2 ⟨γ a, ⟨γ b, γ.monotone h₁, ?_, γ.monotone h₃⟩,
      (hg a v).1 hv⟩
    rwa [← γ.map_top, γ.lt_iff_lt]

/-- The system with the subspaces `W (γ a)`. -/
@[simps]
def reindex : FlatSystem L V where
  space a := A.space (γ a)
  mono := A.mono.comp γ.monotone
  exists_mem_inf {a b v} ha hb := by
    obtain ⟨c, h₁, h₂, h₃⟩ := A.exists_mem_inf ha hb
    exact ⟨γ.symm c, γ.symm_apply_le.2 h₁, γ.symm_apply_le.2 h₂, by rwa [γ.apply_symm_apply]⟩
  vector a := A.vector (γ a)
  vector_mem a := A.vector_mem _
  vector_notMem h := A.vector_notMem (γ.lt_iff_lt.2 h)

omit [TopologicalSpace L] [DiscreteTopology L] [Fintype L] [FiniteDimensional ℝ V] in
theorem unionPart_reindex_subset {x y : L} (h : γ x = y) :
    MapsTo (ContinuousMap.id (OnePoint V)) ((A.reindex γ).unionPart (belowSet x))
      (A.unionPart (belowSet y)) := by
  subst h
  intro z hz v hv
  obtain ⟨a, ⟨b, h₁, h₂, h₃⟩, ha⟩ := hz v hv
  refine ⟨γ a, ⟨γ b, γ.monotone h₁, ?_, γ.monotone h₃⟩, ha⟩
  rwa [← γ.map_top, γ.lt_iff_lt]

variable {γ g}

omit [DiscreteTopology L] in
/-- **Linear automorphisms and the component at the smallest flat**: for a linear automorphism `g`
of `V` and an order automorphism `γ` of `L` with `g (W a) = W (γ a)`, the action of `g` on the
classes concentrated at `⊥` corresponds to the action of `γ` on the cohomology of the cone. -/
theorem conePull_linear (hg : ∀ a v, v ∈ A.space a ↔ g v ∈ A.space (γ a))
    {w : A.PairClasses M n (belowSet ⊥)} (hw : w ∈ A.flatKernel M n ⊥) :
    A.conePull M n (pairPull M n (onePointLinear g)
        (mapsTo_onePointLinear_belowSet hg γ.map_bot) w) =
      pairPull M n (coneOrderMap γ) (mapsTo_coneOrderMap γ) (A.conePull M n w) := by
  have h₁ : ∀ a, g (A.vector a) ∈ (A.reindex γ).space a := fun a => (hg a _).1 (A.vector_mem a)
  have h₂ : ∀ {a b}, b < a → g (A.vector a) ∉ (A.reindex γ).space b := fun {a b} h h' =>
    A.vector_notMem h ((hg b _).2 h')
  let w' : (A.reindex γ).PairClasses M n (belowSet ⊥) :=
    pairPull M n (ContinuousMap.id _) (A.unionPart_reindex_subset γ γ.map_bot) w
  have hw' : w' ∈ (A.reindex γ).flatKernel M n ⊥ := by
    refine (A.reindex γ).mem_flatKernel.2 fun y hy => ?_
    have hy' : ⊥ < γ y := by rwa [← γ.map_bot, γ.lt_iff_lt]
    have h₃ : MapsTo (ContinuousMap.id (OnePoint V)) ((A.reindex γ).unionPart (belowSet y))
        (A.unionPart (belowSet ⊥)) := fun z hz =>
      mapsTo_id_unionPart (belowSet_anti hy'.le) (A.unionPart_reindex_subset γ rfl hz)
    refine (pairPull_pairPull (k := ContinuousMap.id _) (fun _ => rfl) _ _ h₃ w).trans ?_
    refine (pairPull_pairPull (k := ContinuousMap.id _) (fun _ => rfl)
      (A.unionPart_reindex_subset γ rfl)
        (mapsTo_id_unionPart (belowSet_anti hy'.le)) h₃ w).symm.trans
      ?_
    exact (congrArg _ (A.mem_flatKernel.1 hw (γ y) hy')).trans (map_zero _)
  have key := (A.reindex γ).conePull_withVector (fun a => g (A.vector a)) h₁ h₂ hw'
  have hsum : ∀ s : bottomCone L, ∑ a, (coneOrderMap γ s).1 a = ∑ a, s.1 a := fun s =>
    Equiv.sum_comp γ.symm.toEquiv s.1
  -- the two cone maps
  have e₁ : ∀ s, onePointLinear g (A.coneMap s) =
      ((A.reindex γ).withVector (fun a => g (A.vector a)) h₁ h₂).coneMap s := fun s => by
    by_cases h : ∑ a, s.1 a = 1
    · rw [coneMap_of_eq _ h, coneMap_of_eq _ h]
      rfl
    · rw [coneMap_of_ne _ h, coneMap_of_ne _ h]
      change ((g _ : V) : OnePoint V) = _
      rw [map_smul, map_sum]
      simp only [map_smul, withVector_vector]
  have e₂ : ∀ s, A.coneMap (coneOrderMap γ s) = (A.reindex γ).coneMap s := fun s => by
    by_cases h : ∑ a, s.1 a = 1
    · rw [coneMap_of_eq _ h, coneMap_of_eq _ ((hsum s).trans h)]
    · rw [coneMap_of_ne _ h, coneMap_of_ne _ (by rwa [hsum]), hsum]
      congr 2
      refine (Equiv.sum_comp γ.toEquiv fun a => (coneOrderMap γ s).1 a • A.vector a).symm.trans
        (Finset.sum_congr rfl fun a _ => ?_)
      change s.1 (γ.symm (γ a)) • A.vector (γ a) = s.1 a • A.vector (γ a)
      rw [γ.symm_apply_apply]
  have m₁ : MapsTo ((A.reindex γ).withVector (fun a => g (A.vector a)) h₁ h₂).coneMap
      (bottomPart (belowSet ⊥)) (A.unionPart (belowSet ⊥)) := fun s hs =>
    A.unionPart_reindex_subset γ γ.map_bot
      (((A.reindex γ).withVector (fun a => g (A.vector a)) h₁ h₂).mapsTo_coneMap _ hs)
  have m₂ : MapsTo (A.reindex γ).coneMap
      (bottomPart (belowSet ⊥)) (A.unionPart (belowSet ⊥)) := fun s hs =>
    A.unionPart_reindex_subset γ γ.map_bot ((A.reindex γ).mapsTo_coneMap _ hs)
  refine (pairPull_pairPull e₁ _ _ m₁ w).trans (Eq.trans ?_ (pairPull_pairPull e₂ _ _ m₂ w).symm)
  exact (pairPull_pairPull (fun _ => rfl) _ _ m₁ w).symm.trans (key.trans
    (pairPull_pairPull (fun _ => rfl) _ _ m₂ w))

end Linear

end FlatSystem

end TopComb
