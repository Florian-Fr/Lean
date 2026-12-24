module

public import TopComb.AdditiveInvariant.PointedClassesLie.OrbitSpaceFunctor
public import TopComb.AdditiveInvariant.PointedClasses.SuspensionClass
public import TopComb.EquivariantHomotopy.StablePairs.ConeRetraction

/-!
# Iterated suspensions of a pointed space and cubes

For a pointed `G`-space `X` the iterated suspension `Σⁿ X` (`PointedGSpace.iterSusp n X`) is the
quotient of `X × Iⁿ` by the subspace of the points `(x, t)` with `x` the base point or `t` in the
boundary of the cube (`PointedGSpace.isQuotientMap_cubePt`, `PointedGSpace.cubePt_inj`). Pointed
`G`-maps on `Σⁿ X` are given by `G`-maps on `X × Iⁿ` (`PointedGSpace.iterDesc`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction unitInterval

namespace TopComb.PointedGSpace

variable {G : Type} [Group G] {X Y : PointedGSpace.{0} G}

/-! ### The suspension as a quotient of the cylinder -/

/-- The projection `X × I → ΣX` is a quotient map. -/
theorem isQuotientMap_suspPt : IsQuotientMap fun p : X × I ↦ suspPt X p.1 p.2 := by
  have hsurj : Function.Surjective fun p : X × I ↦ suspPt X p.1 p.2 := fun z ↦ by
    obtain ⟨x, t, h⟩ := suspPt_surjective z
    exact ⟨(x, t), h⟩
  refine isQuotientMap_iff_isClosed.2 ⟨hsurj, fun s ↦
    ⟨fun h ↦ h.preimage continuous_suspPt, fun h ↦ ?_⟩⟩
  have hs : Continuous fun p : PUnit.{1} × coneSusp.obj X ↦ p.2 ∈ sᶜ := by
    refine (MappingCone.continuous_prod_iff X.smul_pt (map (constHom X (point G)))).2 ⟨?_, ?_⟩
    · exact (continuous_Prop.2 (isOpen_compl_iff.2 h)).comp continuous_snd
    · exact continuous_of_const fun _ _ ↦ congrArg (· ∈ sᶜ)
        (congrArg (map (coneIncl (constHom X (point G)))).1 (Subsingleton.elim (α := point G) _ _))
  exact isOpen_compl_iff.1 (continuous_Prop.1
    (hs.comp (Continuous.prodMk (continuous_const (y := PUnit.unit)) continuous_id)))

/-- The points `(x, t)` which represent the base point of the suspension. -/
theorem suspPt_eq_pt_iff {x : X} {t : I} :
    suspPt X x t = (coneSusp.obj X).pt ↔ x = X.pt ∨ t = 0 ∨ t = 1 := by
  refine ⟨fun h ↦ ?_, suspPt_eq_pt⟩
  by_contra h'
  exact conePoint_ne_coneIncl (constHom X (point G)) h' (point G).pt
    (h.trans (map (coneIncl (constHom X (point G)))).2.symm)

/-- The projection `X × I → ΣX` is injective outside the preimage of the base point. -/
theorem suspPt_inj {x x' : X} {t t' : I} (h : ¬(x = X.pt ∨ t = 0 ∨ t = 1))
    (h' : suspPt X x t = suspPt X x' t') : x = x' ∧ t = t' :=
  conePoint_inj (constHom X (point G)) h h'

/-- The projection `X × I → ΣX` is equivariant. -/
theorem smul_suspPt (g : G) (x : X) (t : I) : g • suspPt X x t = suspPt X (g • x) t := rfl

/-! ### The iterated suspension -/

/-- **The iterated suspension `Σⁿ X`.** -/
def iterSusp : ℕ → PointedGSpace.{0} G → PointedGSpace.{0} G
  | 0, X => X
  | n + 1, X => coneSusp.obj (iterSusp n X)

/-- The point `[x, t]` of `Σⁿ X`, for `t` in the cube `Iⁿ`. -/
def cubePt : (n : ℕ) → X → (Fin n → I) → iterSusp n X
  | 0, x, _ => x
  | n + 1, x, t => suspPt (iterSusp n X) (cubePt n x (Fin.init t)) (t (Fin.last n))

/-- The projection `X × Iⁿ → ΣⁿX` is equivariant. -/
theorem smul_cubePt (g : G) : ∀ (n : ℕ) (x : X) (t : Fin n → I),
    g • cubePt n x t = cubePt n (g • x) t
  | 0, _, _ => rfl
  | n + 1, x, t => (smul_suspPt g _ _).trans
      (congrArg (suspPt (iterSusp n X) · (t (Fin.last n))) (smul_cubePt g n x (Fin.init t)))

/-- The projection `X × Iⁿ → ΣⁿX` is a quotient map. -/
theorem isQuotientMap_cubePt : ∀ n : ℕ,
    IsQuotientMap fun p : X × (Fin n → I) ↦ cubePt n p.1 p.2
  | 0 => (Homeomorph.prodUnique X (Fin 0 → I)).isQuotientMap
  | n + 1 => by
    let e : X × (Fin (n + 1) → I) ≃ₜ (X × (Fin n → I)) × I :=
      { toFun p := ((p.1, Fin.init p.2), p.2 (Fin.last n))
        invFun q := (q.1.1, Fin.snoc (α := fun _ ↦ I) q.1.2 q.2)
        left_inv p := Prod.ext rfl (Fin.snoc_init_self p.2)
        right_inv q := by simp
        continuous_toFun := by
          refine (continuous_fst.prodMk (continuous_pi fun i ↦ ?_)).prodMk ?_
          · exact (continuous_apply i.castSucc).comp continuous_snd
          · exact (continuous_apply _).comp continuous_snd
        continuous_invFun := continuous_fst.fst.prodMk
          (Continuous.finSnoc (A := fun _ ↦ I)
            (continuous_snd.comp continuous_fst) continuous_snd) }
    exact (isQuotientMap_suspPt (X := iterSusp n X)).comp
      (((isQuotientMap_cubePt n).prodMap_id_of_locallyCompact (C := I)).comp e.isQuotientMap)

/-- The projection `X × Iⁿ → ΣⁿX` is continuous. -/
theorem continuous_cubePt (n : ℕ) : Continuous fun p : X × (Fin n → I) ↦ cubePt n p.1 p.2 :=
  (isQuotientMap_cubePt n).continuous

/-- The projection `X × Iⁿ → ΣⁿX` is surjective. -/
theorem cubePt_surjective {n : ℕ} (z : iterSusp n X) : ∃ x t, cubePt n x t = z := by
  obtain ⟨p, hp⟩ := (isQuotientMap_cubePt n).surjective z
  exact ⟨p.1, p.2, hp⟩

/-- The pairs `(x, t)` which give the base point of `Σⁿ X`. -/
theorem cubePt_eq_pt_iff : ∀ {n : ℕ} {x : X} {t : Fin n → I},
    cubePt n x t = (iterSusp n X).pt ↔ x = X.pt ∨ ∃ i, t i = 0 ∨ t i = 1
  | 0, x, t => by simp only [IsEmpty.exists_iff, or_false]; rfl
  | n + 1, x, t => by
    refine suspPt_eq_pt_iff.trans ?_
    rw [cubePt_eq_pt_iff (n := n), Fin.exists_fin_succ', or_assoc]
    rfl

/-- The projection `X × Iⁿ → ΣⁿX` is injective outside the preimage of the base point. -/
theorem cubePt_inj : ∀ {n : ℕ} {x x' : X} {t t' : Fin n → I}, cubePt n x t ≠ (iterSusp n X).pt →
    cubePt n x t = cubePt n x' t' → x = x' ∧ t = t'
  | 0, _, _, _, _, _, h => ⟨h, Subsingleton.elim _ _⟩
  | n + 1, x, x', t, t', h, h' => by
    have h₀ := mt suspPt_eq_pt_iff.2 h
    obtain ⟨h₁, h₂⟩ := suspPt_inj h₀ h'
    obtain ⟨h₃, h₄⟩ := cubePt_inj (fun h ↦ h₀ (.inl h)) h₁
    refine ⟨h₃, ?_⟩
    rw [← Fin.snoc_init_self t, ← Fin.snoc_init_self t', h₄, h₂]

section Desc

variable {n : ℕ} (F : X → (Fin n → I) → Y) (hF : Continuous fun p : X × (Fin n → I) ↦ F p.1 p.2)
  (hG : ∀ (g : G) x t, F (g • x) t = g • F x t)
  (h : ∀ x t, (x = X.pt ∨ ∃ i, t i = 0 ∨ t i = 1) → F x t = Y.pt)

include h in
/-- A map which is constant on the preimage of the base point is compatible with the projection. -/
theorem cubePt_congr {p q : X × (Fin n → I)} (hpq : cubePt n p.1 p.2 = cubePt n q.1 q.2) :
    F p.1 p.2 = F q.1 q.2 := by
  by_cases hp : cubePt n p.1 p.2 = (iterSusp n X).pt
  · rw [h _ _ (cubePt_eq_pt_iff.1 hp), h _ _ (cubePt_eq_pt_iff.1 (hpq.symm.trans hp))]
  · obtain ⟨h₁, h₂⟩ := cubePt_inj hp hpq
    rw [h₁, h₂]

include hF h in
/-- A map of `X × Iⁿ` which is constant on the preimage of the base point factors through `ΣⁿX`. -/
theorem exists_iterDesc : ∃ L : C(iterSusp n X, Y), ∀ x t, L (cubePt n x t) = F x t := by
  let q : C(X × (Fin n → I), iterSusp n X) := ⟨fun p ↦ cubePt n p.1 p.2, continuous_cubePt n⟩
  have hq : IsQuotientMap q := isQuotientMap_cubePt n
  let F' : C(X × (Fin n → I), Y) := ⟨fun p ↦ F p.1 p.2, hF⟩
  have hc : ∀ p p' : X × (Fin n → I), q p = q p' → F' p = F' p' :=
    fun _ _ hpq ↦ cubePt_congr F h hpq
  exact ⟨hq.lift F' fun p p' ↦ hc p p', fun x t ↦
    ContinuousMap.congr_fun (hq.lift_comp F' fun p p' ↦ hc p p') (x, t)⟩

/-- **Pointed `G`-maps on `Σⁿ X`**: a `G`-map on `X × Iⁿ` which maps the points `(x, t)` with `x`
the base point or `t` in the boundary to the base point defines a pointed `G`-map on `Σⁿ X`. -/
def iterDesc : iterSusp n X ⟶ Y :=
  ⟨⟨(exists_iterDesc F hF h).choose, fun g z ↦ by
    obtain ⟨x, t, rfl⟩ := cubePt_surjective z
    rw [smul_cubePt, (exists_iterDesc F hF h).choose_spec, (exists_iterDesc F hF h).choose_spec,
      hG]⟩, by
    have h₀ := cubePt_eq_pt_iff.2 (.inl rfl : X.pt = X.pt ∨ ∃ i : Fin n, (0 : I) = 0 ∨ (0 : I) = 1)
    exact (congrArg _ h₀.symm).trans
      (((exists_iterDesc F hF h).choose_spec _ _).trans (h _ _ (.inl rfl)))⟩

/-- The values of the induced map on `ΣⁿX`. -/
theorem iterDesc_cubePt (x : X) (t : Fin n → I) :
    (map (iterDesc F hF hG h)).1 (cubePt n x t) = F x t :=
  (exists_iterDesc F hF h).choose_spec x t

end Desc

/-- Two maps on `ΣⁿX` are equal if they agree on the points given by `X × Iⁿ`. -/
theorem iterSusp_hom_ext {n : ℕ} {f f' : iterSusp n X ⟶ Y}
    (h : ∀ x t, (map f).1 (cubePt n x t) = (map f').1 (cubePt n x t)) : f = f' :=
  hom_ext_apply fun z ↦ by
    obtain ⟨x, t, rfl⟩ := cubePt_surjective z
    exact h x t

end TopComb.PointedGSpace
