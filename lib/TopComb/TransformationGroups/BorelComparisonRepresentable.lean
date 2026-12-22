module

public import TopComb.TransformationGroups.BorelComparisonNatural

/-!
# Representation of the two functors on principal spaces

On numerable principal `G`-spaces, the functors `[−,N]_G` and `[P(−),M]` are
represented by `EG × N` and `EG × M` respectively, where the action on `M` is
trivial. A map `u : P N → M` acts under this identification by postcomposition
with `(e,n) ↦ (e,u[e,n])`.
-/

@[expose] public section

noncomputable section

open TauCeti MulAction

namespace TopComb.BorelComparison

open MilnorJoin EquivariantHomotopyClasses

variable {G X N M : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace N] [TopologicalSpace M] [MulAction G X] [MulAction G N] [MulAction G M]

/-- Pairing of equivariant maps. -/
def pair (f : EquivariantMap G X N) (g : EquivariantMap G X M) : EquivariantMap G X (N × M) :=
  ⟨f.toContinuousMap.prodMk g.toContinuousMap,
    fun a x => Prod.ext (f.map_smul a x) (g.map_smul a x)⟩

/-- Equivariant maps to a product with `EG` are homotopic as soon as their second
coordinates are homotopic. -/
theorem homotopic_of_snd {f g : EquivariantMap G X (MilnorJoin G × N)}
    (h : EquivariantHomotopic ((snd G N).comp f) ((snd G N).comp g)) :
    EquivariantHomotopic f g := by
  let φ : EquivariantMap G (MilnorJoin G × N) (MilnorJoin G) :=
    ⟨ContinuousMap.fst, fun _ _ => rfl⟩
  obtain ⟨F⟩ := equivariant_homotopy (f := (φ.comp f).toContinuousMap)
    (g := (φ.comp g).toContinuousMap) (φ.comp f).map_smul (φ.comp g).map_smul
  obtain ⟨H⟩ := h
  exact ⟨⟨F.toHomotopy.prodMk H.toHomotopy, fun t a x => Prod.ext (F.prop' t a x) (H.prop' t a x)⟩⟩

/-- On `G-Bun`, `EG × N` represents the functor `[−,N]_G`. -/
theorem bijective_snd (hX : IsNumerablePrincipal G X) :
    Function.Bijective (postcomp (X := X) (snd G N)) := by
  obtain ⟨l, hl⟩ := hX
  constructor
  · intro x y
    induction x using EquivariantHomotopyClasses.ind with
    | _ f =>
      induction y using EquivariantHomotopyClasses.ind with
      | _ g =>
        intro h
        exact mk_eq_mk_iff.mpr (homotopic_of_snd (mk_eq_mk_iff.mp h))
  · intro x
    induction x using EquivariantHomotopyClasses.ind with
    | _ f => exact ⟨mk (pair ⟨l, hl⟩ f), rfl⟩

section Trivial

variable (ht : ∀ (a : G) (m : M), a • m = m)

/-- Descent to the orbit space for a map to a trivial `G`-space. -/
def descend (ht : ∀ (a : G) (m : M), a • m = m) (f : EquivariantMap G X M) : C(Q G X, M) :=
  ⟨Quotient.lift f (by rintro x y ⟨a, rfl⟩; rw [f.map_smul, ht]),
    isQuotientMap_quotient_mk'.continuous_iff.mpr f.continuous⟩

/-- Pull a map back from the orbit space. -/
def pull (ht : ∀ (a : G) (m : M), a • m = m) (f : C(Q G X, M)) : EquivariantMap G X M :=
  ⟨⟨fun x => f (Quotient.mk _ x), f.continuous.comp continuous_quotient_mk'⟩,
    fun a x => (congrArg f (Quotient.sound (mem_orbit x a))).trans (ht _ _).symm⟩

omit [TopologicalSpace G] in
theorem descend_homotopic [ContinuousConstSMul G X] {f g : EquivariantMap G X M}
    (h : EquivariantHomotopic f g) : (descend ht f).Homotopic (descend ht g) := by
  let d := descend ht (EquivariantMap.id G M)
  have he (k : EquivariantMap G X M) : descend ht k = d.comp (orbitMap k) := by
    ext ⟨x⟩
    rfl
  rw [he, he]
  exact (ContinuousMap.Homotopic.refl d).comp (orbitMap_homotopic h)

omit [TopologicalSpace G] in
theorem pull_homotopic {f g : C(Q G X, M)} (h : f.Homotopic g) :
    EquivariantHomotopic (pull ht f) (pull ht g) := by
  obtain ⟨H⟩ := h
  let q : C(X, Q G X) := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  refine ⟨⟨H.comp (ContinuousMap.Homotopy.refl q), fun t a x => ?_⟩⟩
  change H (t, q (a • x)) = a • H (t, q x)
  rw [ht, show q (a • x) = q x from Quotient.sound (mem_orbit _ _)]

/-- Maps into a trivial `G`-space correspond on homotopy classes to maps out of the
orbit space. -/
def descendEquiv [ContinuousConstSMul G X] (ht : ∀ (a : G) (m : M), a • m = m) :
    EquivariantHomotopyClasses G X M ≃ Classes (Q G X) M where
  toFun := Quotient.map (descend ht) fun _ _ h => descend_homotopic ht h
  invFun := Quotient.map (pull ht) fun _ _ h => pull_homotopic ht h
  left_inv := by
    intro c
    induction c using EquivariantHomotopyClasses.ind
    rfl
  right_inv := by
    intro c
    induction c using Classes.ind with
    | _ f =>
      exact congrArg Classes.mk (show descend ht (pull ht f) = f by ext ⟨x⟩; rfl)

/-- The map on total spaces representing a comparison class. -/
def total (ht : ∀ (a : G) (m : M), a • m = m) (u : C(P G N, M)) :
    EquivariantMap G (MilnorJoin G × N) (MilnorJoin G × M) :=
  pair ⟨ContinuousMap.fst, fun _ _ => rfl⟩ (pull ht u)

variable [IsTopologicalGroup G] [ContinuousConstSMul G X]

/-- The `M`-valued functor of the Borel construction is represented on principal
spaces by `EG × M` with trivial action on the second factor. -/
def represented (ht : ∀ (a : G) (m : M), a • m = m) (hX : IsNumerablePrincipal G X) :
    EquivariantHomotopyClasses G X (MilnorJoin G × M) ≃ Classes (P G X) M :=
  ((Equiv.ofBijective _ (bijective_snd (N := M) hX)).trans (descendEquiv ht)).trans (rEquiv hX)

variable [ContinuousConstSMul G N]

/-- The comparison square for a representative of a class in `[X,EG × N]_G`. -/
theorem represented_apply (hX : IsNumerablePrincipal G X) (u : C(P G N, M))
    (f : EquivariantMap G X (MilnorJoin G × N)) :
    represented ht hX (mk ((total ht u).comp f)) =
      (Classes.mk u).comp (Classes.mk (map ((snd G N).comp f))) := by
  have h : (orbitMap f).comp (r G X) = (r G (MilnorJoin G × N)).comp (map f) :=
    (r_natural f).symm
  have hv : ((orbitMap f).comp (r G X)).Homotopic (map ((snd G N).comp f)) := by
    rw [h, map_comp]
    exact map_snd_homotopic.symm.comp (ContinuousMap.Homotopic.refl _)
  have he : (descend ht ((snd G M).comp ((total ht u).comp f))).comp (r G X) =
      u.comp ((orbitMap f).comp (r G X)) := by
    ext ⟨x⟩
    rfl
  change Classes.mk ((descend ht ((snd G M).comp ((total ht u).comp f))).comp (r G X)) = _
  rw [he]
  exact Classes.mk_eq_iff.mpr ((ContinuousMap.Homotopic.refl u).comp hv)

/-- Bijectivity of a component of the transformation is detected by postcomposition
with its representing map on total spaces. -/
theorem test_iff (hX : IsNumerablePrincipal G X) (u : C(P G N, M)) :
    Function.Bijective (fun c : EquivariantHomotopyClasses G X N =>
      (Classes.mk u).comp (PMap c)) ↔
    Function.Bijective (postcomp (X := X) (total ht u)) := by
  let F := fun c : EquivariantHomotopyClasses G X N => (Classes.mk u).comp (PMap c)
  have he : F ∘ postcomp (X := X) (snd G N) =
      represented ht hX ∘ postcomp (total ht u) := by
    funext c
    induction c using EquivariantHomotopyClasses.ind with
    | _ f => exact (represented_apply ht hX u f).symm
  exact (Function.Bijective.of_comp_iff F (bijective_snd (N := N) hX)).symm.trans
    (he ▸ (represented ht hX).bijective.of_comp_iff' _)

end Trivial

end TopComb.BorelComparison
