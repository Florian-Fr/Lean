module

public import TopComb.WreathPower.WreathDetection

@[expose] public section

/-!
# Detection for products of groups

Let `F` be a field. A family of homomorphisms `φ i : A i → G` *detects* the cohomology of `G` if a
class of `Hⁿ(G; F)` is zero as soon as its restrictions along the homomorphisms `φ i` are zero.

* `WreathPower.JointlyInjective.hom_of_degenerate`: joint injectivity in cohomology passes from
  cosimplicial modules `M → N i` to the linear operations on a simplicial module with values in
  them.
* `WreathPower.Detects.prod`: **if the homomorphisms `φ i` detect the cohomology of `G`, then the
  homomorphisms `φ i × id` detect the cohomology of `G × K`** for all finite groups `K`.
-/

noncomputable section

open Finset

namespace TopComb.WreathPower

open ReducedPower SimplicialSet

variable {F : Type} [Field F]

/-- **Joint injectivity passes to linear operations** on a simplicial module of finite type and of
finite dimension. -/
theorem JointlyInjective.hom_of_degenerate {M : CosimplicialModule F} {I : Type*}
    {N : I → CosimplicialModule F} {f : ∀ i, CosimplicialModule.Hom M (N i)}
    (hf : JointlyInjective f) (V : SimplicialModule F) [∀ m, FiniteDimensional F (V.obj m)] {L : ℕ}
    (hL : ∀ m, L < m → degenerate V m = ⊤) : JointlyInjective fun i => homPush V (f i) := by
  intro m φ hφ h
  obtain ⟨β, _, _, W, ι, ρ, hW, hs⟩ := exists_decomposition V hL
  have h₁ : φ = ∑ b, (homPull (ρ b) M).app m ((homPull (ι b) M).app m φ) := by
    refine LinearMap.ext fun x => ?_
    refine Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm
    exact (congrArg (φ : V.obj m →ₗ[F] M.obj m) (hs m x).symm).trans (map_sum _ _ _)
  rw [h₁]
  refine Submodule.sum_mem _ fun b _ => (homPull (ρ b) _).app_mem_cob ?_
  have hW' : JointlyInjective fun i => homPush (W b) (f i) := by
    obtain ⟨q, -, hq | hq⟩ := hW b
    · rw [hq]
      exact jointlyInjective_hom_normCochains q
    · rw [hq]
      exact hf.hom_normCocycles q
  refine hW' m _ (by rw [← CosimplicialModule.Hom.app_d, hφ, map_zero]) fun i => ?_
  exact (homPull (ι b) (N i)).app_mem_cob (h i)

/-! ### Products of simplicial sets -/

section Product

/-- The product of simplicial sets. -/
abbrev product (X Y : SimplicialSet) : SimplicialSet where
  obj m := X.obj m × Y.obj m
  map f x := (X.map f x.1, Y.map f x.2)
  map_id x := Prod.ext (X.map_id x.1) (Y.map_id x.2)
  map_comp f g x := Prod.ext (X.map_comp f g x.1) (Y.map_comp f g x.2)

/-- The product of maps of simplicial sets. -/
abbrev productMap {X X' Y Y' : SimplicialSet} (s : SimplicialSet.Hom X X')
    (t : SimplicialSet.Hom Y Y') : SimplicialSet.Hom (product X Y) (product X' Y') where
  app m x := (s.app m x.1, t.app m x.2)
  naturality f x := Prod.ext (s.naturality f x.1) (t.naturality f x.2)

/-- The identity of a simplicial set. -/
abbrev idHom (Y : SimplicialSet) : SimplicialSet.Hom Y Y := ⟨fun _ y => y, fun _ _ => rfl⟩

variable (F) in
/-- The cochains of a product as linear operations on the chains of the second factor. -/
def uncurryFuns (X Y : SimplicialSet) :
    CosimplicialModule.Hom (hom (free F Y) (funs F X)) (funs F (product X Y)) where
  app m :=
    { toFun := fun φ x => (φ : (Y.obj m →₀ F) →ₗ[F] X.obj m → F) (Finsupp.single x.2 1) x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality f φ := funext fun x => congrArg
    (fun v => (φ : (Y.obj _ →₀ F) →ₗ[F] X.obj _ → F) v (X.map f x.1)) (free_map_single f x.2 1)

theorem uncurryFuns_bijective (X Y : SimplicialSet) (m : ℕ) :
    Function.Bijective ((uncurryFuns F X Y).app m) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun φ hφ => ?_
    exact Finsupp.lhom_ext' fun y => LinearMap.ext_ring (funext fun x => congrFun hφ (x, y))
  · intro c
    refine ⟨Finsupp.linearCombination F fun y x => c (x, y), funext fun x => ?_⟩
    exact (congrFun (Finsupp.linearCombination_single F 1 x.2) x.1).trans (one_smul F _)

theorem free_degenerate {Y : SimplicialSet} {L : ℕ}
    (hY : ∀ m (y : Y.obj m), ∃ μ : Cell m L, ∃ z, Y.map μ z = y) {m : ℕ} (hm : L < m) :
    degenerate (free F Y) m = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
  | single y r =>
    obtain ⟨μ, z, rfl⟩ := hY m y
    rw [← free_map_single]
    refine map_mem_degenerate (V := free F Y) (fun h => ?_) _
    have := Fintype.card_le_of_injective μ h
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega

/-- **Joint injectivity passes to products** with a simplicial set with finitely many simplices in
every dimension. -/
theorem JointlyInjective.productMap {I : Type*} {X : SimplicialSet} {X' : I → SimplicialSet}
    {s : ∀ i, SimplicialSet.Hom (X' i) X} (hs : JointlyInjective fun i => funsPull F (s i))
    (Y : SimplicialSet) [∀ m, Finite (Y.obj m)] :
    JointlyInjective fun i => funsPull F (productMap (s i) (idHom Y)) := by
  classical
  intro m c hc h
  let Z := Y.skeleton m
  have : ∀ m, Finite (Z.obj m) := fun m => inferInstanceAs (Finite {y : Y.obj m // _})
  have : ∀ m, FiniteDimensional F ((free F Z).obj m) := fun m =>
    inferInstanceAs (FiniteDimensional F (Z.obj m →₀ F))
  let ι : SimplicialSet.Hom Z Y := ⟨fun _ y => y.1, fun _ _ => rfl⟩
  have hZ := hs.hom_of_degenerate (free F Z) (L := m) fun l hl => free_degenerate (fun l y => by
    obtain ⟨μ, z, h⟩ := y.2
    exact ⟨μ, ⟨z, OrderHom.id, z, Y.map_id z⟩, Subtype.ext h⟩) hl
  obtain ⟨φ, hφ⟩ := (uncurryFuns_bijective X Z m).2
    ((funsPull F (WreathPower.productMap (idHom X) ι)).app m c)
  have hφ' : φ ∈ (hom (free F Z) (funs F X)).cob m := by
    refine hZ m φ ((uncurryFuns_bijective X Z (m + 1)).1 ?_) fun i => ?_
    · rw [CosimplicialModule.Hom.app_d, hφ, ← CosimplicialModule.Hom.app_d, hc, map_zero, map_zero]
    · refine mem_cob_of_bijective (uncurryFuns F (X' i) Z) (uncurryFuns_bijective _ _) ?_
      have h₁ := (funsPull F (WreathPower.productMap (idHom (X' i)) ι)).app_mem_cob (h i)
      refine (congrArg (· ∈ (funs F (product (X' i) Z)).cob m) (funext fun x => ?_)).mp h₁
      exact (congrFun hφ ((s i).app m x.1, x.2)).symm
  have h₁ := (uncurryFuns F X Z).app_mem_cob hφ'
  rw [hφ] at h₁
  cases m with
  | zero =>
    refine (CosimplicialModule.mem_cob_zero _).2 (funext fun x => ?_)
    exact congrFun ((CosimplicialModule.mem_cob_zero _).1 h₁)
      (x.1, ⟨x.2, Y.exists_map_eq le_rfl x.2⟩)
  | succ m =>
    obtain ⟨b, hb⟩ := (CosimplicialModule.mem_cob_succ _).1 h₁
    refine (CosimplicialModule.mem_cob_succ _).2
      ⟨fun x => b (x.1, ⟨x.2, Y.exists_map_eq (Nat.le_succ m) x.2⟩), funext fun x => ?_⟩
    refine Eq.trans ?_ (congrFun hb (x.1, ⟨x.2, Y.exists_map_eq le_rfl x.2⟩))
    rw [funs_d_apply, funs_d_apply]

end Product

/-! ### Products of groups -/

section Groups

variable (F) in
/-- **Detection**: a class of `Hⁿ(G; F)` is zero if its restrictions along the homomorphisms `φ i`
are zero. -/
def Detects {I : Type*} {A : I → Type} [∀ i, Group (A i)] {G : Type} [Group G]
    (φ : ∀ i, A i →* G) : Prop :=
  ∀ (n : ℕ) (x : groupCohomology (Rep.trivial F G F) n), (∀ i, trivialRes F (φ i) n x = 0) → x = 0

variable {I : Type*} {A : I → Type} [∀ i, Group (A i)] {G K : Type} [Group G] [Group K]

theorem detects_iff {φ : ∀ i, A i →* G} : Detects F φ ↔
    JointlyInjective fun i => funsPull F (orbitsMap (φ i) (φ i) (map_mul (φ i))) := by
  constructor
  · intro h n c hc hφ
    obtain ⟨x, h₀, hx⟩ := exists_class hc
    exact h₀.1 (h n x fun i => (hx (φ i)).2 (hφ i))
  · intro h n x hφ
    obtain ⟨c, hc, h₀, hx⟩ := exists_cochain x
    exact h₀.2 (h n c hc fun i => (hx (φ i)).1 (hφ i))

/-- The orbits of the tuples in a product of groups. -/
def orbitsProd (G K : Type) [Group G] [Group K] :
    SimplicialSet.Hom (orbits (G × K) (G × K)) (product (orbits G G) (orbits K K)) where
  app m x := ((orbitsMap (.fst G K) Prod.fst fun _ _ => rfl).app m x,
    (orbitsMap (.snd G K) Prod.snd fun _ _ => rfl).app m x)
  naturality f x := by
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl

theorem orbitsProd_bijective (m : ℕ) : Function.Bijective ((orbitsProd G K).app m) := by
  constructor
  · intro x y h
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    obtain ⟨t, rfl⟩ := Quotient.exists_rep y
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Prod.fst h)
    obtain ⟨k, hk⟩ := Quotient.exact (congrArg Prod.snd h)
    exact orbitMk_eq (g, k) fun i => Prod.ext (congrFun hg i) (congrFun hk i)
  · rintro ⟨x, y⟩
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    obtain ⟨t, rfl⟩ := Quotient.exists_rep y
    exact ⟨orbitMk fun i => (s i, t i), rfl⟩

/-- **Detection for products**: if the homomorphisms `φ i` detect the cohomology of `G`, then the
homomorphisms `φ i × id` detect the cohomology of `G × K`, for a finite group `K`. -/
theorem Detects.prod {φ : ∀ i, A i →* G} (h : Detects F φ) (K : Type) [Group K] [Finite K] :
    Detects F fun i => (φ i).prodMap (.id K) := by
  refine detects_iff.2 fun n c hc hφ => ?_
  have hb := fun (G : Type) [Group G] =>
    funsPull_bijective (F := F) (orbitsProd G K) orbitsProd_bijective
  obtain ⟨b, rfl⟩ := (hb G n).2 c
  refine (funsPull F (orbitsProd G K)).app_mem_cob
    ((detects_iff.1 h).productMap (orbits K K) n b ((hb G (n + 1)).1 ?_) fun i => ?_)
  · rw [CosimplicialModule.Hom.app_d, hc, map_zero]
  · refine mem_cob_of_bijective (funsPull F (orbitsProd (A i) K)) (hb (A i)) ?_
    refine (congrArg (· ∈ (funs F (orbits (A i × K) (A i × K))).cob n)
      (funext fun x => ?_)).mp (hφ i)
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    rfl

end Groups

end TopComb.WreathPower
