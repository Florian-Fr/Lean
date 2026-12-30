module

public import TopComb.EquivariantDiagonal.Basic
public import TopComb.EquivariantDiagonal.ManifoldClasses
public import TopComb.EquivariantDiagonal.ManifoldComponents
public import Mathlib.Algebra.DirectSum.Module

/-!
# Equivariant cohomology of spaces with an involution, modulo two

Let `X` be a space with an involution `t`, and let `A` be a subset with `t(A) ⊆ A`. The equivariant
cohomology `H_G^n(X, A)` with coefficients in `ℤ/2`, for the group `G` with two elements, is the
cohomology `InvolutiveComplex.Cohomology` of the singular chain complex of `X` relative to the
chains in `A`.

* `singularComplex t ht`: the singular chain complex of `X` with the involution.
* `EqCoh t ht A n`: the group `H_G^n(X, A)`.
* `forget`: the map `H_G^n(X, A) → Hⁿ(X, A)` that forgets the action, with values in the singular
  cohomology of the pair.
* `forget_injective`: if `H^j(X, A) = 0` for all `j < n`, then `forget` is injective in degree `n`.
-/

@[expose] public section

noncomputable section

open Set TopComb TopComb.InvolutionDegree DirectSum

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X]

/-! ### The singular chain complex -/

/-- The direct sum of the groups of singular chains modulo two. -/
abbrev Total (X : Type) [TopologicalSpace X] : Type := ⨁ q, Chain X q

variable (X) in
/-- The inclusion of the chains of degree `q`. -/
abbrev inc (q : ℕ) : Chain X q →ₗ[ZMod 2] Total X := DirectSum.lof (ZMod 2) ℕ (Chain X) q

variable (X) in
/-- The component of degree `q`. -/
abbrev prj (q : ℕ) : Total X →ₗ[ZMod 2] Chain X q := DirectSum.component (ZMod 2) ℕ (Chain X) q

theorem prj_inc (q : ℕ) (c : Chain X q) : prj X q (inc X q c) = c := DirectSum.component.lof_self ..

theorem prj_inc_ne {p q : ℕ} (h : p ≠ q) (c : Chain X p) : prj X q (inc X p c) = 0 :=
  (DirectSum.component.of ..).trans (dite_eq_right h)

theorem total_ext {B : Type} [AddCommGroup B] [Module (ZMod 2) B] {u v : Total X →ₗ[ZMod 2] B}
    (h : ∀ q c, u (inc X q c) = v (inc X q c)) : u = v :=
  DirectSum.linearMap_ext _ fun q => LinearMap.ext (h q)

variable (X) in
/-- The boundary on the direct sum of the chain groups. -/
def totalBd : Total X →ₗ[ZMod 2] Total X :=
  DirectSum.toModule (ZMod 2) ℕ _ fun
    | 0 => 0
    | q + 1 => inc X q ∘ₗ bd X q

theorem totalBd_succ (q : ℕ) (c : Chain X (q + 1)) :
    totalBd X (inc X (q + 1) c) = inc X q (bd X q c) := DirectSum.toModule_lof ..

theorem totalBd_zero (c : Chain X 0) : totalBd X (inc X 0 c) = 0 := DirectSum.toModule_lof ..

/-- The push-forward on the direct sum of the chain groups. -/
def totalPush {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) : Total X →ₗ[ZMod 2] Total Y :=
  DirectSum.toModule (ZMod 2) ℕ _ fun q => inc Y q ∘ₗ push f q

theorem totalPush_inc {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (q : ℕ) (c : Chain X q) :
    totalPush f (inc X q c) = inc Y q (push f q c) := DirectSum.toModule_lof ..

theorem prj_totalBd (q : ℕ) (x : Total X) :
    prj X q (totalBd X x) = bd X q (prj X (q + 1) x) := by
  have h : prj X q ∘ₗ totalBd X = bd X q ∘ₗ prj X (q + 1) := total_ext fun p c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    cases p with
    | zero => rw [totalBd_zero, map_zero, prj_inc_ne (Nat.succ_ne_zero q).symm, map_zero]
    | succ p =>
      rw [totalBd_succ]
      rcases eq_or_ne p q with rfl | hp
      · rw [prj_inc, prj_inc]
      · rw [prj_inc_ne hp, prj_inc_ne (by omega), map_zero]
  exact LinearMap.congr_fun h x

theorem prj_totalPush {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (q : ℕ) (x : Total X) :
    prj Y q (totalPush f x) = push f q (prj X q x) := by
  have h : prj Y q ∘ₗ totalPush f = push f q ∘ₗ prj X q := total_ext fun p c => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, totalPush_inc]
    rcases eq_or_ne p q with rfl | hp
    · rw [prj_inc, prj_inc]
    · rw [prj_inc_ne hp, prj_inc_ne hp, map_zero]
  exact LinearMap.congr_fun h x

theorem isInternal_range_inc : DirectSum.IsInternal fun q => LinearMap.range (inc X q) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun q => Submodule.disjoint_def.2 ?_) DFinsupp.iSup_range_lsingle
  rintro _ ⟨c, rfl⟩ h
  have h1 : ⨆ p, ⨆ (_ : p ≠ q), LinearMap.range (inc X p) ≤ LinearMap.ker (prj X q) :=
    iSup₂_le fun p hp => by
      rintro _ ⟨c, rfl⟩
      exact prj_inc_ne hp c
  have h2 : prj X q (inc X q c) = 0 := h1 h
  rw [prj_inc] at h2
  rw [h2, map_zero]

/-- The singular chain complex modulo two of a space with an involution. -/
def singularComplex (t : C(X, X)) (ht : ∀ x, t (t x) = x) : InvolutiveComplex (Total X) where
  gr q := LinearMap.range (inc X q)
  d := totalBd X
  swap := totalPush t
  internal := isInternal_range_inc
  d_mem := by
    rintro q _ ⟨c, rfl⟩
    exact ⟨_, (totalBd_succ q c).symm⟩
  d_zero := by
    rintro _ ⟨c, rfl⟩
    exact totalBd_zero c
  d_d := fun x => by
    refine LinearMap.congr_fun (f := totalBd X ∘ₗ totalBd X) (g := 0) (total_ext fun q c => ?_) x
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    match q with
    | 0 => rw [totalBd_zero, map_zero]
    | 1 => rw [totalBd_succ, totalBd_zero]
    | q + 2 => rw [totalBd_succ, totalBd_succ, bd_bd, map_zero]
  swap_mem := by
    rintro q _ ⟨c, rfl⟩
    exact ⟨_, (totalPush_inc t q c).symm⟩
  swap_swap := fun x => by
    refine LinearMap.congr_fun (f := totalPush t ∘ₗ totalPush t) (g := .id)
      (total_ext fun q c => ?_) x
    rw [LinearMap.comp_apply, totalPush_inc, totalPush_inc, push_push_self t ht]
    rfl
  swap_d := fun x => by
    refine LinearMap.congr_fun (f := totalPush t ∘ₗ totalBd X) (g := totalBd X ∘ₗ totalPush t)
      (total_ext fun q c => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, totalPush_inc]
    cases q with
    | zero => rw [totalBd_zero, totalBd_zero, map_zero]
    | succ q => rw [totalBd_succ, totalBd_succ, totalPush_inc, bd_push]

/-- The chains in a subset. -/
def relSub (A : Set X) : Submodule (ZMod 2) (Total X) :=
  ⨅ q, (InvolutionDegree.supp A q).comap (prj X q)

theorem mem_relSub {A : Set X} {x : Total X} :
    x ∈ relSub A ↔ ∀ q, prj X q x ∈ InvolutionDegree.supp A q :=
  Submodule.mem_iInf _

theorem inc_mem_relSub {A : Set X} {q : ℕ} {c : Chain X q} (hc : c ∈ InvolutionDegree.supp A q) :
    inc X q c ∈ relSub A := mem_relSub.2 fun p => by
  rcases eq_or_ne q p with rfl | hp
  · rwa [prj_inc]
  · rw [prj_inc_ne hp]
    exact Submodule.zero_mem _

theorem totalPush_mem_relSub {Y : Type} [TopologicalSpace Y] {f : C(X, Y)} {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) {x : Total X} (hx : x ∈ relSub A) : totalPush f x ∈ relSub B :=
  mem_relSub.2 fun q => by
    rw [prj_totalPush]
    exact push_mem_supp hf (mem_relSub.1 hx q)

variable {t : C(X, X)} {ht : ∀ x, t (t x) = x} {A : Set X} {n : ℕ}

theorem stable_relSub (htA : MapsTo t A A) : (singularComplex t ht).Stable (relSub A) where
  d_mem x hx := mem_relSub.2 fun q => by
    change prj X q (totalBd X x) ∈ _
    rw [prj_totalBd]
    exact bd_mem_supp (mem_relSub.1 hx _)
  swap_mem _ hx := totalPush_mem_relSub htA hx

variable (t ht A n) in
/-- The equivariant cohomology `H_G^n(X, A)` modulo two of a space with an involution, relative to
an invariant subset. -/
abbrev EqCoh : Type := (singularComplex t ht).Cohomology (relSub A) n

/-! ### Functionals and families of cochains -/

theorem ev_values (L : Chain X n →ₗ[ZMod 2] ZMod 2) : ev (fun σ => L (simplexChain σ)) = L := by
  let e := TauCeti.cochainValuesEquiv (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
    (TopCat.toSSet.obj (TopCat.of X)) n
  have h : (fun σ => L (simplexChain σ)) = e (ModuleCat.ofHom L) := funext fun σ =>
    (TauCeti.cochainValuesEquiv_apply (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) _ n
      (ModuleCat.ofHom L) σ).symm
  rw [h]
  exact congrArg ModuleCat.Hom.hom (e.symm_apply_apply (ModuleCat.ofHom L))

theorem cochain_ext {φ ψ : Cochain X n} (h : ∀ c, ev φ c = ev ψ c) : φ = ψ := funext fun σ => by
  rw [← ev_simplexChain φ, h, ev_simplexChain]

theorem simplexChain_mem_supp {σ : Simp X n} (h : range σ.map ⊆ A) :
    simplexChain σ ∈ InvolutionDegree.supp A n := by
  obtain ⟨τ, rfl⟩ := exists_push_eq (f := incl A) Topology.IsEmbedding.subtypeVal
    (h.trans Subtype.range_coe.superset)
  exact mem_supp_iff_exists.2 ⟨simplexChain τ, push_simplexChain _ τ⟩

/-- The component of degree `q` of a functional on all chains, as a cochain. -/
def compo (u : Total X →ₗ[ZMod 2] ZMod 2) (q : ℕ) : Cochain X q :=
  fun σ => u (inc X q (simplexChain σ))

theorem ev_compo (u : Total X →ₗ[ZMod 2] ZMod 2) (q : ℕ) (c : Chain X q) :
    ev (compo u q) c = u (inc X q c) :=
  LinearMap.congr_fun (ev_values (u ∘ₗ inc X q)) c

/-- The functional with given components. -/
def ofFamily (f : ∀ q, Cochain X q) : Total X →ₗ[ZMod 2] ZMod 2 :=
  DirectSum.toModule (ZMod 2) ℕ _ fun q => ev (f q)

theorem ofFamily_inc (f : ∀ q, Cochain X q) (q : ℕ) (c : Chain X q) :
    ofFamily f (inc X q c) = ev (f q) c := DirectSum.toModule_lof ..

theorem compo_ofFamily (f : ∀ q, Cochain X q) (q : ℕ) : compo (ofFamily f) q = f q :=
  funext fun σ => (ofFamily_inc f q _).trans (ev_simplexChain _ σ)

theorem eq_of_compo {u v : Total X →ₗ[ZMod 2] ZMod 2} (h : ∀ q, compo u q = compo v q) : u = v :=
  total_ext fun q c => by rw [← ev_compo, h, ev_compo]

theorem compo_add (u v : Total X →ₗ[ZMod 2] ZMod 2) (q : ℕ) :
    compo (u + v) q = compo u q + compo v q := rfl

theorem compo_coboundary_zero (u : Total X →ₗ[ZMod 2] ZMod 2) :
    compo ((singularComplex t ht).coboundary u) 0 = compo u 0 + pull t (compo u 0) :=
  cochain_ext fun c => by
    rw [ev_compo, InvolutiveComplex.coboundary_apply]
    change u (totalBd X _) + _ + u (totalPush t _) = _
    rw [totalBd_zero, map_zero, zero_add, totalPush_inc, ev_add, ← ev_push, ev_compo, ev_compo]

theorem compo_coboundary_succ (u : Total X →ₗ[ZMod 2] ZMod 2) (q : ℕ) :
    compo ((singularComplex t ht).coboundary u) (q + 1) =
      cobd q (compo u q) + (compo u (q + 1) + pull t (compo u (q + 1))) :=
  cochain_ext fun c => by
    rw [ev_compo, InvolutiveComplex.coboundary_apply]
    change u (totalBd X _) + _ + u (totalPush t _) = _
    rw [totalBd_succ, totalPush_inc, ev_add, ev_add, ← ev_push, ← ev_bd, ev_compo, ev_compo,
      ev_compo, add_assoc]

/-- The cochains of a pair in terms of their components. -/
theorem mem_cochains_iff {u : Total X →ₗ[ZMod 2] ZMod 2} :
    u ∈ (singularComplex t ht).cochains (relSub A) n ↔
      (∀ q, Van A (compo u q)) ∧ ∀ q, n ≤ q → compo u q = 0 := by
  constructor
  · intro h
    exact ⟨fun q => van_iff.2 fun σ hσ => h.1 _ (inc_mem_relSub (simplexChain_mem_supp hσ)),
      fun q hq => funext fun σ => h.2 q hq _ ⟨_, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · classical
      rw [← DirectSum.sum_support_of x, map_sum]
      refine Finset.sum_eq_zero fun q _ => ?_
      exact (ev_compo u q (x q)).symm.trans (ev_eq_zero (h1 q) (mem_relSub.1 hx q))
    · rintro q hq _ ⟨c, rfl⟩
      rw [← ev_compo, h2 q hq, ev_zero]

/-! ### Forgetting the action -/

theorem compo_cocycle {u : Total X →ₗ[ZMod 2] ZMod 2}
    (hu : u ∈ (singularComplex t ht).cocycles (relSub A) n) :
    Van A (compo u n) ∧ cobd n (compo u n) = 0 := by
  obtain ⟨h1, h2⟩ := mem_cochains_iff.1 hu.1
  refine ⟨h1 n, ?_⟩
  have h3 := compo_coboundary_succ (t := t) (ht := ht) u n
  rw [LinearMap.mem_ker.1 hu.2, h2 (n + 1) le_rfl] at h3
  exact ((add_zero _).symm.trans h3.symm)

/-- The class in the singular cohomology of the pair of an equivariant cocycle. -/
def forgetCocycle (n : ℕ) : (singularComplex t ht).cocycles (relSub A) n →ₗ[ZMod 2] RelCoh A n :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk'
    (fun u => cls A (compo u.1 n) (compo_cocycle u.2))
    fun u v => cls_add (compo_cocycle u.2) (compo_cocycle v.2) _)

theorem forgetCocycle_apply (u : (singularComplex t ht).cocycles (relSub A) n) :
    forgetCocycle n u = cls A (compo u.1 n) (compo_cocycle u.2) := rfl

/-- **Forgetting the action**: the map `H_G^n(X, A) → Hⁿ(X, A)`. -/
def forget (n : ℕ) : EqCoh t ht A n →ₗ[ZMod 2] RelCoh A n :=
  Submodule.liftQ _ (forgetCocycle n) (by
    rintro ⟨_, h⟩ ⟨w, hw, rfl⟩
    refine (cls_eq_zero_iff (compo_cocycle h)).2 ?_
    obtain ⟨h1, h2⟩ := mem_cochains_iff.1 hw
    cases n with
    | zero =>
      change compo ((singularComplex t ht).coboundary w) 0 = 0
      rw [compo_coboundary_zero, h2 0 le_rfl]
      rfl
    | succ n =>
      refine ⟨compo w n, h1 n, ?_⟩
      change _ = compo ((singularComplex t ht).coboundary w) (n + 1)
      rw [compo_coboundary_succ, h2 (n + 1) le_rfl]
      exact (add_zero _).symm)

theorem forget_cls (u : (singularComplex t ht).cocycles (relSub A) n) :
    forget n ((singularComplex t ht).cls (relSub A) n u) =
      cls A (compo u.1 n) (compo_cocycle u.2) := rfl

theorem mem_coboundaries_of_cob (htA : MapsTo t A A) :
    ∀ n, (∀ j < n, Acyclic A j) → ∀ u ∈ (singularComplex t ht).cocycles (relSub A) n,
      Cob A (compo u n) → u ∈ (singularComplex t ht).coboundaries (relSub A) n
  | 0, _, u, hu, h => by
    have h1 : u = 0 := eq_of_compo fun q => by
      cases q with
      | zero => exact h
      | succ q => exact (mem_cochains_iff.1 hu.1).2 _ (by omega)
    rw [h1]
    exact Submodule.zero_mem _
  | n + 1, hA, u, hu, ⟨w, hw, hdw⟩ => by
    classical
    have hdw' : cobd n w = compo u (n + 1) := hdw
    let W : Total X →ₗ[ZMod 2] ZMod 2 := ofFamily fun q => if h : q = n then h ▸ w else 0
    have hWn : compo W n = w := by rw [compo_ofFamily]; simp
    have hWq : ∀ q, q ≠ n → compo W q = 0 := fun q hq => by rw [compo_ofFamily]; simp [hq]
    have hW : W ∈ (singularComplex t ht).cochains (relSub A) (n + 1) := by
      refine mem_cochains_iff.2 ⟨fun q => ?_, fun q hq => hWq q (by omega)⟩
      rcases eq_or_ne q n with rfl | hq
      · rw [hWn]
        exact hw
      · rw [hWq q hq]
        exact fun _ _ => rfl
    have hDW := coboundary_mem_cocycles htA hW
    let v := u + (singularComplex t ht).coboundary W
    have hv : v ∈ (singularComplex t ht).cocycles (relSub A) (n + 1) := add_mem hu hDW
    have hv1 : compo v (n + 1) = 0 := by
      rw [compo_add, compo_coboundary_succ, hWn, hWq (n + 1) (by omega), hdw']
      change _ + (_ + (0 + 0)) = _
      rw [add_zero, add_zero, cochain_add_self]
    have hv2 : v ∈ (singularComplex t ht).cocycles (relSub A) n := by
      refine ⟨mem_cochains_iff.2 ⟨(mem_cochains_iff.1 hv.1).1, fun q hq => ?_⟩, hv.2⟩
      rcases eq_or_ne q (n + 1) with rfl | hq'
      · exact hv1
      · exact (mem_cochains_iff.1 hv.1).2 q (by omega)
    have h3 := compo_cocycle hv2
    obtain ⟨W', hW', hd⟩ := mem_coboundaries_of_cob htA n (fun j hj => hA j (by omega)) v hv2
      (hA n (by omega) _ h3.1 h3.2)
    refine ⟨W' + W, add_mem (InvolutiveComplex.cochains_mono (Nat.le_succ n) hW') hW, ?_⟩
    rw [map_add, hd]
    exact (add_assoc _ _ _).trans ((congrArg _ (add_self_zero _)).trans (add_zero _))
where
  coboundary_mem_cocycles (htA : MapsTo t A A) {n : ℕ} {W : Total X →ₗ[ZMod 2] ZMod 2}
      (hW : W ∈ (singularComplex t ht).cochains (relSub A) n) :
      (singularComplex t ht).coboundary W ∈ (singularComplex t ht).cocycles (relSub A) n :=
    InvolutiveComplex.coboundaries_le _ (stable_relSub htA) n ⟨W, hW, rfl⟩

/-- **Uniqueness of equivariant classes.** If the cohomology of the pair is zero in degrees below
`n`, then a class of degree `n` in the equivariant cohomology is determined by its image in the
cohomology of the pair. -/
theorem forget_injective (htA : MapsTo t A A) (hA : ∀ j < n, Subsingleton (RelCoh A j)) :
    Function.Injective (forget (t := t) (ht := ht) (A := A) n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, rfl⟩ := InvolutiveComplex.cls_surjective _ _ _ x
  rw [forget_cls, cls_eq_zero_iff] at hx
  exact (InvolutiveComplex.cls_eq_zero _).2 (mem_coboundaries_of_cob htA n
    (fun j hj => acyclic_iff.2 (hA j hj)) u.1 u.2 hx)

end TopComb.EquivariantDiagonal
