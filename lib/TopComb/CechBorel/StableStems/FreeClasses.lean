module

public import TopComb.CechBorel.StableStems.Additivity
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# The class of a map of spheres in the stable stem

Every map `Sᴺ → X` into a simply connected space is freely homotopic to a pointed map, and pointed
maps that are freely homotopic have the same class in `π_N(X, x)`. Hence a map
`φ : Sᴷ⁺ᵐ → Sᵐ` has a class `[φ]` in the stable stem `πˢ_K` without any condition on base points.

* `TopComb.Cech.freeClass`: the class in `π_N(X, x)` of a map `Sᴺ → X`, `X` simply connected.
* `TopComb.Cech.stableClass`: the class `[φ] ∈ πˢ_K` of `φ : Sᴷ⁺ᵐ → Sᵐ`.
* `TopComb.Cech.stableClass_eq_of_homotopic`, `TopComb.Cech.stableClass_eq_zero_of_nullhomotopic`,
  `TopComb.Cech.stableClass_toSphere`: its invariance under free homotopy, its value on
  null-homotopic maps and its value on pointed maps.
* `TopComb.Cech.stemSquare_stableClass_eq_one_iff`: `H_{K+1}[φ] = 1` if and only if `Sq^{K+1}` is
  nonzero on `Ȟᵐ` of the mapping cone of `φ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TopComb.Smith Metric Module
open TauCeti
open scoped unitInterval Topology.Homotopy

namespace TopComb.Cech

open CechBorel

local notation "north" => TauCeti.sphereNorthPole

section Free

variable {N : ℕ} [NeZero N] {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Every map `Sᴺ → X` into a simply connected space is freely homotopic to a pointed map. -/
theorem exists_homotopic_toSphere (x : X) (f : C(UnitSphere (N + 1), X)) :
    ∃ p : Ω^ (Fin N) X x, f.Homotopic (GenLoop.toSphere p) := by
  let p₀ := (GenLoop.sphereEquiv N X (f (north N))).symm ⟨f, rfl⟩
  have h : GenLoop.toSphere p₀ = f :=
    (GenLoop.coe_sphereEquiv_apply p₀).symm.trans (congrArg Subtype.val
      ((GenLoop.sphereEquiv N X (f (north N))).apply_symm_apply ⟨f, rfl⟩))
  obtain ⟨γ⟩ := PathConnectedSpace.joined (f (north N)) x
  refine ⟨TauCeti.GenLoop.transport γ p₀, ?_⟩
  have h1 := (TauCeti.GenLoop.collarHomotopyAlong γ p₀).homotopic_toSphere
  rwa [h] at h1

omit [SimplyConnectedSpace X] in
theorem homotopic_toSphere_mem_orbit {x : X} {p q : Ω^ (Fin N) X x}
    (h : (GenLoop.toSphere p).Homotopic (GenLoop.toSphere q)) :
    ∃ γ : Path x x, loopClass q = homotopyGroupTransport γ (loopClass p) := by
  obtain ⟨H⟩ := h
  have h1 := TauCeti.GenLoop.homotopic_map_transport H (GenLoop.toSphere_sphereNorthPole p)
    (GenLoop.toSphere_sphereNorthPole q) (sphereGenLoop N)
  rw [GenLoop.map_toSphere_sphereGenLoop, GenLoop.map_toSphere_sphereGenLoop] at h1
  exact ⟨_, (Quotient.sound (s := GenLoop.Homotopic.setoid (Fin N) x) h1).trans
    (homotopyGroupTransport_mk _ p).symm⟩

/-- Pointed maps into a simply connected space that are freely homotopic have the same class. -/
theorem loopClass_eq_of_homotopic_toSphere {x : X} {p q : Ω^ (Fin N) X x}
    (h : (GenLoop.toSphere p).Homotopic (GenLoop.toSphere q)) : loopClass p = loopClass q := by
  obtain ⟨γ, h1⟩ := homotopic_toSphere_mem_orbit h
  rw [h1, ← fundamentalGroup_smul_mk, fundamentalGroup_smul_eq_self]

/-- **The class of a free map**: the class in `π_N(X, x)` of a map `f : Sᴺ → X` into a simply
connected space, that is, the class of any pointed map freely homotopic to `f`. -/
def freeClass (x : X) (f : C(UnitSphere (N + 1), X)) : π_ N X x :=
  loopClass (exists_homotopic_toSphere x f).choose

theorem freeClass_eq {x : X} {f : C(UnitSphere (N + 1), X)} {p : Ω^ (Fin N) X x}
    (h : f.Homotopic (GenLoop.toSphere p)) : freeClass x f = loopClass p :=
  loopClass_eq_of_homotopic_toSphere ((exists_homotopic_toSphere x f).choose_spec.symm.trans h)

end Free

section Stable

instance simplyConnectedSpace_unitSphere (j : ℕ) : SimplyConnectedSpace (UnitSphere (j + 2 + 1)) :=
  (ContinuousMap.HomotopyEquiv.refl _).simplyConnectedSpace_of_sphere_euclideanSpace
    (Nat.le_add_left 2 j)

/-- The class in the stable stem `πˢ_K` of a map `Sᴷ⁺ᴹ⁻¹ → Sᴹ⁻¹` of unit spheres of `ℝᴷ⁺ᴹ` and
`ℝᴹ`: see `TopComb.Cech.stableClass`. -/
def stableClassAux (K : ℕ) : ∀ M, C(UnitSphere (K + M), UnitSphere M) → stableStem K
  | j + 3, φ => stableStem.ι K j (Additive.ofMul
      (freeClass (N := K + j + 2) (X := UnitSphere (j + 2 + 1)) (north (j + 2)) φ))
  | _, _ => 0

/-- **The class of a map of spheres in the stable stem**: for `φ : Sᴺ⁻¹ → Sᴹ⁻¹`, a map of the unit
spheres of `ℝᴺ` and `ℝᴹ` with `N = K + M`, the class `[φ] ∈ πˢ_K`. If `M ≥ 3`, then `Sᴹ⁻¹` is simply
connected and `[φ]` is the image in the stable stem of the class in `π_{N-1}(Sᴹ⁻¹)` of any pointed
map freely homotopic to `φ`. If `M ≤ 2`, then `[φ]` is defined as `0`; for `K ≥ 1` all maps
`Sᴺ⁻¹ → Sᴹ⁻¹` are null-homotopic in this case, `Sᴹ⁻¹` being empty, `S⁰` or `S¹`. -/
def stableClass (K : ℕ) {N M : ℕ} (h : N = K + M) (φ : C(UnitSphere N, UnitSphere M)) :
    stableStem K :=
  stableClassAux K M (h ▸ φ)

/-- The class in the stable stem of a map freely homotopic to a pointed map. -/
theorem stableClass_eq_ι {K j : ℕ} (h : K + j + 2 + 1 = K + (j + 2 + 1))
    {φ : C(UnitSphere (K + j + 2 + 1), UnitSphere (j + 2 + 1))}
    {p : Ω^ (Fin (K + j + 2)) (UnitSphere (j + 2 + 1)) (north (j + 2))}
    (hp : φ.Homotopic (GenLoop.toSphere p)) :
    stableClass K h φ = stableStem.ι K j (Additive.ofMul (loopClass p)) :=
  congrArg (fun a => stableStem.ι K j (Additive.ofMul a)) (freeClass_eq hp)

/-- **The class of a pointed map** in the stable stem is the image of its homotopy class. -/
theorem stableClass_toSphere {K j : ℕ} (h : K + j + 2 + 1 = K + (j + 2 + 1))
    (p : Ω^ (Fin (K + j + 2)) (UnitSphere (j + 2 + 1)) (north (j + 2))) :
    stableClass K h (GenLoop.toSphere p) = stableStem.ι K j (Additive.ofMul (loopClass p)) :=
  stableClass_eq_ι h (.refl _)

/-- **Homotopy invariance** of the class in the stable stem, under free homotopies. -/
theorem stableClass_eq_of_homotopic {K N M : ℕ} (h : N = K + M)
    {φ ψ : C(UnitSphere N, UnitSphere M)} (hφ : φ.Homotopic ψ) :
    stableClass K h φ = stableClass K h ψ := by
  subst h
  match M, φ, ψ, hφ with
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ => rfl
  | j + 3, φ, ψ, hφ =>
    obtain ⟨p, hp⟩ := exists_homotopic_toSphere (N := K + j + 2) (X := UnitSphere (j + 2 + 1))
      (north (j + 2)) ψ
    exact (stableClass_eq_ι rfl (hφ.trans hp)).trans (stableClass_eq_ι rfl hp).symm

/-- The class of a null-homotopic map in the stable stem is zero. -/
theorem stableClass_eq_zero_of_nullhomotopic {K N M : ℕ} (h : N = K + M)
    {φ : C(UnitSphere N, UnitSphere M)} (hφ : φ.Nullhomotopic) : stableClass K h φ = 0 := by
  subst h
  match M, φ, hφ with
  | 0, _, _ | 1, _, _ | 2, _, _ => rfl
  | j + 3, φ, ⟨y, hy⟩ =>
    obtain ⟨γ⟩ := PathConnectedSpace.joined y (north (j + 2) : UnitSphere (j + 2 + 1))
    have h1 : φ.Homotopic (GenLoop.toSphere (GenLoop.const :
        Ω^ (Fin (K + j + 2)) (UnitSphere (j + 2 + 1)) (north (j + 2)))) := by
      rw [GenLoop.toSphere_const]
      exact hy.trans ⟨{ toFun := fun p => γ p.1
                        continuous_toFun := by fun_prop
                        map_zero_left := fun _ => γ.source
                        map_one_left := fun _ => γ.target }⟩
    exact (stableClass_eq_ι rfl h1).trans (map_zero (stableStem.ι K j).hom)

/-- **The homomorphism `H_{K+1}` and the mapping cone**: for `φ : Sᴺ⁻¹ → Sᵐ`, `N = K + m + 1`,
`K ≥ 1`, the value of `H_{K+1} : πˢ_K → ℤ₂` on `[φ]` is `1` if and only if `Sq^{K+1}` is nonzero on
`Ȟᵐ` of the mapping cone of `φ`. -/
theorem stemSquare_stableClass_eq_one_iff {K N m : ℕ} (hK : 1 ≤ K) (h : N = K + (m + 1))
    (h' : K + 1 + m = N) (φ : C(UnitSphere N, UnitSphere (m + 1))) :
    stemSquare K hK (stableClass K h φ) = 1 ↔ sq (∅ : Set (MapCone φ)) (K + 1) m N h' ≠ 0 := by
  subst h
  match m, φ, h' with
  | 0, φ, h' | 1, φ, h' =>
    refine iff_of_false (fun h1 => zero_ne_one ((map_zero (stemSquare K hK)).symm.trans h1)) ?_
    exact not_not.2 (sq_eq_zero _ (by omega))
  | j + 2, φ, h' =>
    obtain ⟨p, hp⟩ := exists_homotopic_toSphere (N := K + j + 2) (X := UnitSphere (j + 2 + 1))
      (north (j + 2)) φ
    have h1 := stableClass_eq_ι rfl hp
    refine (iff_of_eq (congrArg (fun a => stemSquare K hK a = 1) h1)).trans ?_
    refine (stemSquare_ι_mk_eq_one_iff hK j p (by omega)).trans ?_
    exact (sq_mapCone_ne_zero_iff_of_homotopic (N := K + j + 2) (Nat.le_add_left 2 j) (by omega)
      (by omega) hp).symm

end Stable

end TopComb.Cech
