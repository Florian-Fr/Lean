module

public import TopComb.EquivariantHomotopy.Suspension.DiskPair
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Spaces with vanishing homotopy groups and spaces of maps with fixed boundary values

* `TopComb.PiVanishBelow n X`: the space `X` is not empty and its homotopy groups `π_k(X, x)`,
  `k < n`, are trivial. This holds if and only if the map from `X` to a point is `n`-connected
  (`TopComb.isNConnected_toUnit_iff`).
* `TopComb.RelMaps B β X`: the space of maps `P → X` which agree with `β` on `B ⊆ P`. If `(P, B)`
  is homeomorphic to `(Dᵏ, S^{k-1})` and `f : X → X'` is `(n + k)`-connected, then composition with
  `f` is an `n`-connected map of the spaces of maps (`TopComb.isNConnected_relMapsComp`).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

section Vanish

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The space `X` is not empty and `π_k(X, x)` is trivial for all `k < n` and all base points. In
the notation of tom Dieck, *Transformation Groups*, p. 108: `Hur(X) ≥ n`. -/
def PiVanishBelow (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ k < n, ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)

theorem PiVanishBelow.mono (h : PiVanishBelow n X) {m : ℕ} (hm : m ≤ n) : PiVanishBelow m X :=
  ⟨h.1, fun k hk ↦ h.2 k (hk.trans_le hm)⟩

theorem subsingleton_homotopyGroup_unit (k : ℕ) (x : PUnit) :
    Subsingleton (HomotopyGroup (Fin k) PUnit x) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quotient.inductionOn with | _ p => ?_
  induction b using Quotient.inductionOn with | _ p' => ?_
  exact congrArg _ (GenLoop.ext _ _ fun _ ↦ rfl)

/-- A space satisfies `π_k = 0` for `k < n` if and only if its map to a point is `n`-connected. -/
theorem isNConnected_toUnit_iff :
    (ContinuousMap.const X PUnit.unit : C(X, PUnit)).IsNConnected n ↔ PiVanishBelow n X := by
  constructor
  · intro h
    obtain ⟨x, -⟩ := h.exists_joined PUnit.unit
    refine ⟨⟨x⟩, fun k hk x ↦ ?_⟩
    have := subsingleton_homotopyGroup_unit k PUnit.unit
    exact ⟨fun a b ↦ h.injective k hk x (Subsingleton.elim _ _)⟩
  · rintro ⟨⟨x⟩, h⟩
    refine ⟨fun _ ↦ ⟨x, Joined.refl _⟩, fun k hk x ↦ ?_, fun k hk x b ↦ ?_⟩
    · have := h k hk x
      exact fun a b _ ↦ Subsingleton.elim a b
    · have := subsingleton_homotopyGroup_unit k ((ContinuousMap.const X PUnit.unit) x)
      exact ⟨Quotient.mk _ GenLoop.const, Subsingleton.elim _ _⟩

/-- Triviality of the homotopy groups below `n` passes along `n`-connected maps `X → Y`. -/
theorem PiVanishBelow.of_isNConnected (hX : PiVanishBelow n X) {f : C(X, Y)}
    (hf : f.IsNConnected n) : PiVanishBelow n Y := by
  refine ⟨hX.1.map f, fun k hk y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.exists_joined y
  have := hX.2 k hk x
  have h : Subsingleton (HomotopyGroup (Fin k) Y (f x)) := (hf.surjective k hk.le x).subsingleton
  exact (homotopyGroupEquivOfPath (N := Fin k) hx.somePath).symm.injective.subsingleton

/-- Triviality of the homotopy groups below `n` passes back along `n`-connected maps `X → Y`. -/
theorem PiVanishBelow.of_isNConnected' [Nonempty X] (hY : PiVanishBelow n Y) {f : C(X, Y)}
    (hf : f.IsNConnected n) : PiVanishBelow n X :=
  ⟨inferInstance, fun k hk x ↦ by
    have := hY.2 k hk (f x)
    exact (hf.injective k hk x).subsingleton⟩

theorem PiVanishBelow.of_homotopyEquiv (hX : PiVanishBelow n X)
    (e : ContinuousMap.HomotopyEquiv X Y) : PiVanishBelow n Y :=
  hX.of_isNConnected (e.isWeakHomotopyEquivalence.isNConnected n)

/-- The homotopy groups of a path connected space are trivial if they are trivial at one base
point. -/
theorem piVanishBelow_of_basepoint [PathConnectedSpace X] (x₀ : X)
    (h : ∀ k, k + 1 < n → Subsingleton (HomotopyGroup (Fin (k + 1)) X x₀)) :
    PiVanishBelow n X := by
  refine ⟨⟨x₀⟩, fun k hk x ↦ ?_⟩
  cases k with
  | zero =>
    have : Subsingleton (ZerothHomotopy X) :=
      (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
    exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
  | succ k =>
    have := h k hk
    exact (homotopyGroupEquivOfPath (N := Fin (k + 1))
      (PathConnectedSpace.somePath x₀ x)).symm.injective.subsingleton

/-- If `X` is path connected and `π_k(Ω X)` is trivial for `k < n`, then `π_k(X)` is trivial for
`k < n + 1`. -/
theorem PiVanishBelow.of_loops [PathConnectedSpace X] {x₀ : X}
    (h : PiVanishBelow n (Path x₀ x₀)) : PiVanishBelow (n + 1) X := by
  refine piVanishBelow_of_basepoint x₀ fun k hk ↦ ?_
  cases k with
  | zero =>
    have h0 := h.2 0 (by omega) (Path.refl x₀)
    have h1 : Subsingleton (ZerothHomotopy (Path x₀ x₀)) :=
      (HomotopyGroup.pi0EquivZerothHomotopy (x := Path.refl x₀)).symm.injective.subsingleton
    have h2 : Subsingleton (FundamentalGroup X x₀) :=
      (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
        (x := x₀)).symm.injective.subsingleton
    exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
  | succ k =>
    have h0 := h.2 (k + 1) (by omega) (Path.refl x₀)
    exact (HomotopyGroup.pathLoopSpaceMulEquiv (X := X) (x := x₀)
      k).symm.injective.subsingleton

end Vanish

/-! ### Maps with fixed boundary values -/

section RelMaps

variable {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] {X X' : Type*}
  [TopologicalSpace X] [TopologicalSpace X']

/-- The space of maps `P → X` which agree with `β` on `B`, with the compact-open topology. -/
abbrev RelMaps (B : Set P) (β : P → X) : Type _ := {w : C(P, X) // EqOn w β B}

/-- The inclusion of the space of maps with fixed boundary values into the space of all maps. -/
def relMapsVal (B : Set P) (β : P → X) : C(RelMaps B β, C(P, X)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Composition with `f : X → X'` as a map of the spaces of maps with fixed boundary values. -/
def relMapsComp {B : Set P} {β : P → X} {β' : P → X'} (f : C(X, X'))
    (h : ∀ s ∈ B, f (β s) = β' s) : C(RelMaps B β, RelMaps B β') where
  toFun w := ⟨f.comp w.1, fun s hs ↦ (congrArg f (w.2 hs)).trans (h s hs)⟩
  continuous_toFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val) _

@[simp]
theorem relMapsComp_apply {B : Set P} {β : P → X} {β' : P → X'} (f : C(X, X'))
    (h : ∀ s ∈ B, f (β s) = β' s) (w : RelMaps B β) (s : P) :
    (relMapsComp f h w).1 s = f (w.1 s) := rfl

/-- The map into a space of maps with fixed boundary values which is adjoint to a map on a
product. -/
def relMapsCurry {T : Type*} [TopologicalSpace T] {B : Set P} {β : P → X} (φ : C(T × P, X))
    (h : ∀ t, ∀ s ∈ B, φ (t, s) = β s) : C(T, RelMaps B β) where
  toFun t := ⟨φ.curry t, fun s hs ↦ h t s hs⟩
  continuous_toFun := Continuous.subtype_mk φ.curry.continuous _

@[simp]
theorem relMapsCurry_apply {T : Type*} [TopologicalSpace T] {B : Set P} {β : P → X}
    (φ : C(T × P, X)) (h : ∀ t, ∀ s ∈ B, φ (t, s) = β s) (t : T) (s : P) :
    (relMapsCurry φ h t).1 s = φ (t, s) := rfl

/-- The map on a product which is adjoint to a map into a space of maps. -/
def relMapsUncurry [LocallyCompactSpace P] {T : Type*} [TopologicalSpace T] {B : Set P}
    {β : P → X} (g : C(T, RelMaps B β)) : C(T × P, X) :=
  ContinuousMap.uncurry ((relMapsVal B β).comp g)

@[simp]
theorem relMapsUncurry_apply [LocallyCompactSpace P] {T : Type*} [TopologicalSpace T] {B : Set P}
    {β : P → X} (g : C(T, RelMaps B β)) (t : T) (s : P) : relMapsUncurry g (t, s) = (g t).1 s :=
  rfl

/-- If `(P, B)` is a disk pair of dimension `k` and `f` has the disk lifting property in dimension
`q + k`, then composition with `f` has the disk lifting property in dimension `q`. -/
theorem HasDiskLifting.relMapsComp [LocallyCompactSpace P] {B : Set P} {k : ℕ}
    (hP : IsDiskPair B k) {β : P → X} (hβ : ContinuousOn β B) {β' : P → X'} {f : C(X, X')}
    (h : ∀ s ∈ B, f (β s) = β' s) {q : ℕ} (hf : HasDiskLifting f (q + k)) :
    HasDiskLifting (relMapsComp f h) q := by
  classical
  intro a b hab
  have hcl := hP.isClosed
  set D : Set (CubeDisk q × P) := {w | w.1 ∈ CubeDisk.boundary q ∨ w.2 ∈ B} with hD
  let k : CubeDisk q × P → X := fun w ↦
    if hw : w.1 ∈ CubeDisk.boundary q then (a ⟨w.1, hw⟩).1 w.2 else β w.2
  have hkB : ∀ w : CubeDisk q × P, w.2 ∈ B → k w = β w.2 := fun w hw ↦ by
    simp only [k]
    split_ifs with h1
    · exact (a ⟨w.1, h1⟩).2 hw
    · rfl
  have hk : ContinuousOn k D := by
    have hcov : D = {w | w.1 ∈ CubeDisk.boundary q} ∪ {w | w.2 ∈ B} := rfl
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((CubeDisk.isClosed_boundary q).preimage continuous_fst) (hcl.preimage continuous_snd)
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun w : {w : CubeDisk q × P | w.1 ∈ CubeDisk.boundary q} ↦
          relMapsUncurry a (⟨w.1.1, w.2⟩, w.1.2) := by fun_prop
      refine this.congr fun w ↦ ?_
      have h2 : k w.1 = (a ⟨w.1.1, w.2⟩).1 w.1.2 := dite_eq_left w.2
      exact h2.symm
    · exact (hβ.comp continuous_snd.continuousOn fun w hw ↦ hw).congr fun w hw ↦ hkB w hw
  have hkb : ∀ w ∈ D, relMapsUncurry b w = f (k w) := by
    rintro ⟨x, s⟩ hw
    by_cases hx : x ∈ CubeDisk.boundary q
    · have : k (x, s) = (a ⟨x, hx⟩).1 s := dite_eq_left hx
      rw [this]
      exact congrArg (fun w : RelMaps B β' ↦ w.1 s) (hab ⟨x, hx⟩)
    · have hs := hw.resolve_left hx
      rw [hkB (x, s) hs, h s hs]
      exact (b x).2 hs
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hf.exists_lift_pair ((IsDiskPair.cubeDisk q).prod hP)
    ⟨fun w ↦ k w, hk.domRestrict⟩ (relMapsUncurry b) fun w ↦ hkb w w.2
  have hav : ∀ w ∈ D, a' w = k w := fun w hw ↦ ha' ⟨w, hw⟩
  refine ⟨relMapsCurry a' fun x s hs ↦ (hav (x, s) (.inr hs)).trans (hkB _ hs), fun x ↦ ?_,
    relMapsCurry (L.comp (Homeomorph.prodAssoc I (CubeDisk q) P : C(_, _))) fun r s hs ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_⟩
  · exact Subtype.ext (ContinuousMap.ext fun s ↦ (hav (x, s) (.inl x.2)).trans (dite_eq_left x.2))
  · exact (hLs r.1 ⟨(r.2, s), .inr hs⟩).trans ((b r.2).2 hs)
  · exact Subtype.ext (ContinuousMap.ext fun s ↦ hL0 (x, s))
  · exact Subtype.ext (ContinuousMap.ext fun s ↦ hL1 (x, s))
  · exact Subtype.ext (ContinuousMap.ext fun s ↦ hLs t ⟨(x, s), .inl x.2⟩)

/-- If `(P, B)` is a disk pair of dimension `k` and `f` is `(n + k)`-connected, then composition
with `f` is an `n`-connected map of the spaces of maps on `P` with fixed values on `B`. -/
theorem isNConnected_relMapsComp [LocallyCompactSpace P] {B : Set P} {k : ℕ}
    (hP : IsDiskPair B k) {β : P → X} (hβ : ContinuousOn β B) {β' : P → X'} {f : C(X, X')}
    (h : ∀ s ∈ B, f (β s) = β' s) {n : ℕ} (hf : f.IsNConnected (n + k)) :
    (relMapsComp f h).IsNConnected n :=
  isNConnected_of_hasDiskLifting fun _ hq ↦
    (hf.hasDiskLifting (by omega)).relMapsComp hP hβ h

/-- The exponential law for spaces of maps with constant boundary values. -/
def relMapsProd [LocallyCompactSpace P] [LocallyCompactSpace P'] (B : Set P) (B' : Set P')
    (x₀ : X) : RelMaps B (fun _ ↦ (⟨ContinuousMap.const P' x₀, fun _ _ ↦ rfl⟩ :
        RelMaps B' (fun _ ↦ x₀))) ≃ₜ
      RelMaps {w : P × P' | w.1 ∈ B ∨ w.2 ∈ B'} (fun _ ↦ x₀) where
  toFun w := ⟨relMapsUncurry w.1, fun r hr ↦ hr.elim
    (fun hs ↦ congrArg (fun v : RelMaps B' (fun _ ↦ x₀) ↦ v.1 r.2) (w.2 hs))
    fun ht ↦ (w.1 r.1).2 ht⟩
  invFun v := ⟨relMapsCurry v.1 fun s t ht ↦ v.2 (.inr ht), fun s hs ↦
    Subtype.ext (ContinuousMap.ext fun t ↦ v.2 (.inl hs))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (ContinuousMap.continuous_uncurry.comp
    ((ContinuousMap.continuous_postcomp (relMapsVal B' (fun _ ↦ x₀))).comp
      continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (ContinuousMap.isInducing_postcomp (relMapsVal B' (fun _ ↦ x₀))
      ⟨rfl⟩).continuous_iff.2 ?_
    exact ContinuousMap.continuous_curry.comp continuous_subtype_val

/-- The space of loops is the space of maps `I → X` with constant values on the end points. -/
def relMapsInterval (x₀ : X) : RelMaps ({0, 1} : Set I) (fun _ ↦ x₀) ≃ₜ Path x₀ x₀ where
  toFun w := ⟨w.1, w.2 (.inl rfl), w.2 (.inr rfl)⟩
  invFun γ := ⟨γ.toContinuousMap, fun _ ht ↦ ht.elim (fun h ↦ (congrArg γ h).trans γ.source)
    fun h ↦ (congrArg γ h).trans γ.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_induced_dom _

end RelMaps

end TopComb
