module

public import TopComb.Unknot.SublevelChart
public import TopComb.Unknot.LocatedCorner
public import TopComb.Unknot.Expansion

@[expose] public section

/-!
# Intrinsic expansion invariance for one located step

* `SupportedC2Stmt` (**S0**, proved as `TopComb.supportedC2Stmt`): codimension-0 expansion
  invariance with support. For a corner prism collapse `X = Y ∪ φ(prism)` inside the interior of a
  compact polyhedron `P ⊆ ℝ^m`, a neighbourhood `W` of the prism and a neighbourhood function `ψ'`
  of `Y`, there is a neighbourhood function `ψ` of `X` equal to `ψ'` off `W`, and the small sublevel
  sets of `ψ` and `ψ'` are PL homeomorphic by maps that are the identity off `W`.
* `isPLOn_ite_closedBall`: gluing two PL maps, one on a closed ball and one off a smaller open
  ball, where they agree in between.
* `exists_step`: the same statement intrinsically in a compact polyhedron `M ⊆ ℝˢ`, for a step
  `Z₀ ∪ C ↘ Z₀` along an affine prism cell `C` inside one chart piece. The step is moved into the
  chart (where it is an affine prism collapse in the open cube), `SupportedC2Stmt` is applied with
  `W` the part of the open cube over `ball x (3r/4)`, and everything is glued back with the
  identity.
-/

noncomputable section

open Set Metric Filter Topology TopComb

namespace TopComb

/-- **S0**: codimension-0 expansion invariance with support, for a corner prism (height zero on
the wall `x i₀ = 0`) inside `int P`. -/
def SupportedC2Stmt : Prop :=
  ∀ (m : ℕ) (P X Y : Set (Fin m → ℝ)) (k : ℕ) (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) (i₀ : Fin (k + 1)), IsCompactPolyhedron P →
    IsPrismCollapse X Y k φ a b → (∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) →
    φ '' prism a b ⊆ interior P → ∀ W ∈ 𝓝ˢ (φ '' prism a b), ∀ ψ' : (Fin m → ℝ) → ℝ,
    IsNbhdFn P Y ψ' → ∃ ψ : (Fin m → ℝ) → ℝ, IsNbhdFn P X ψ ∧ (∀ x ∈ P \ W, ψ x = ψ' x) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ x ≤ ε} {x ∈ P | ψ' x ≤ ε},
        ∀ x : {x ∈ P | ψ x ≤ ε}, (x : Fin m → ℝ) ∉ W → (Φ.toHomeomorph x : Fin m → ℝ) = x

section Glue

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

open Classical in
/-- **Gluing across a spherical shell.** -/
theorem isPLOn_ite_closedBall {s : Set E} {x : E} {ρ r : ℝ} (hρr : ρ < r) {f₁ f₂ : E → F}
    (h₁ : TauCeti.IsPLOn f₁ (s ∩ closedBall x r)) (h₂ : TauCeti.IsPLOn f₂ (s \ ball x ρ))
    (h12 : ∀ y ∈ s, y ∈ closedBall x r → y ∉ ball x ρ → f₁ y = f₂ y) :
    TauCeti.IsPLOn (fun y => if y ∈ closedBall x r then f₁ y else f₂ y) s := by
  refine TauCeti.isPLOn_of_locally fun y hy => ?_
  by_cases hyr : dist y x < r
  · refine ⟨ball x r, isOpen_ball, hyr, ?_⟩
    refine (h₁.mono (inter_subset_inter_right _ ball_subset_closedBall)).congr fun z hz => ?_
    simp [ball_subset_closedBall hz.2]
  · refine ⟨(closedBall x ρ)ᶜ, isClosed_closedBall.isOpen_compl, ?_, ?_⟩
    · simp only [mem_compl_iff, mem_closedBall, not_le]
      linarith [not_lt.1 hyr]
    · refine (h₂.mono fun z (hz : z ∈ s ∩ (closedBall x ρ)ᶜ) =>
        ⟨hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩).congr fun z hz => ?_
      by_cases hzr : z ∈ closedBall x r
      · simp only [hzr, ↓reduceIte]
        exact h12 z hz.1 hzr fun h => hz.2 (ball_subset_closedBall h)
      · simp [hzr]

end Glue

/-- A PL homeomorphism of sublevel sets that is the identity off `W`, where the two functions
agree off `W`, maps the part in `W` into `W`. -/
theorem PLEquiv.mem_of_fix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S S' W : Set E}
    (Φ : PLEquiv S S') (hfix : ∀ x : S, (x : E) ∉ W → (Φ.toHomeomorph x : E) = x)
    (hSS' : ∀ x ∈ S', x ∉ W → x ∈ S) (x : S) (hx : (x : E) ∈ W) : (Φ.toHomeomorph x : E) ∈ W := by
  by_contra h
  have hy : (Φ.toHomeomorph x : E) ∈ S := hSS' _ (Φ.toHomeomorph x).2 h
  have := hfix ⟨_, hy⟩ h
  have heq : Φ.toHomeomorph ⟨_, hy⟩ = Φ.toHomeomorph x := Subtype.ext this
  have := Φ.toHomeomorph.injective heq
  rw [← this] at hx
  exact h hx

/-- **S4: intrinsic expansion invariance for one located step.** -/
theorem exists_step (hS0 : SupportedC2Stmt) {s m : ℕ} {M : Set (Fin s → ℝ)}
    (P : ChartPiece s m M) {Z₀ C K : Set (Fin s → ℝ)} (hcell : IsCornerPrismCell C K)
    (hCΔ : C ⊆ P.Δ) (hCM : C ⊆ M) (hZ₀ : IsClosed Z₀) (hCZ : C ∩ Z₀ = K)
    {ψ' : (Fin s → ℝ) → ℝ} (hψ' : IsNbhdFn M Z₀ ψ') :
    ∃ ψ : (Fin s → ℝ) → ℝ, IsNbhdFn M (Z₀ ∪ C) ψ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Nonempty (PLEquiv {y ∈ M | ψ y ≤ ε} {y ∈ M | ψ' y ≤ ε}) := by
  classical
  obtain ⟨k, φ, a, b, i₀, had, hinj, hdeg, rfl, rfl⟩ := hcell
  set x := P.x
  set r := P.r
  have hr := P.r_pos
  set Q := unitCube m
  have hQc : IsClosed Q := (isCompact_unitCube m).isClosed
  -- the cell in the chart
  have hCball : φ '' prism a b ⊆ closedBall x (r / 2) := hCΔ.trans P.Δ_sub
  have hCB : ∀ p ∈ prism a b, φ p ∈ closedBall x r ∩ M := fun p hp =>
    ⟨closedBall_subset_closedBall (by linarith) (hCball ⟨p, hp, rfl⟩), hCM ⟨p, hp, rfl⟩⟩
  set φ' := P.A.toAffineMap.comp φ
  have hφ'eq : ∀ p ∈ prism a b, φ' p = P.h (φ p) := fun p hp =>
    (P.affine (φ p) ⟨hCM ⟨p, hp, rfl⟩, hCΔ ⟨p, hp, rfl⟩⟩).symm
  have hgh : ∀ y ∈ closedBall x r ∩ M, P.g (P.h y) = y := fun y hy => P.gh (P.ball_sub hy)
  have hφ'inj : InjOn φ' (prism a b) := fun p hp q hq h => by
    rw [hφ'eq p hp, hφ'eq q hq] at h
    have := congrArg P.g h
    rw [hgh _ (hCB p hp), hgh _ (hCB q hq)] at this
    exact hinj hp hq this
  let Y' : Set (Fin m → ℝ) := {z | z ∈ Q ∧ P.g z ∈ Z₀}
  have hY'c : IsClosed Y' :=
    P.g_pl.continuousOn.preimage_isClosed_of_isClosed hQc hZ₀
  have hcap : φ' '' prism a b ∩ Y' = φ' '' prismKept a b := by
    apply Subset.antisymm
    · rintro _ ⟨⟨p, hp, rfl⟩, -, hgz⟩
      rw [hφ'eq p hp, hgh _ (hCB p hp)] at hgz
      obtain ⟨q, hq, hqp⟩ := (hCZ.symm ▸ ⟨⟨p, hp, rfl⟩, hgz⟩ : φ p ∈ φ '' prismKept a b)
      have := hinj hq.1 hp hqp
      subst this
      exact ⟨q, hq, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨p, hp.1, rfl⟩, ?_, ?_⟩
      · rw [hφ'eq p hp.1]; exact P.h_maps (P.ball_sub (hCB p hp.1))
      · rw [hφ'eq p hp.1, hgh _ (hCB p hp.1)]
        exact (hCZ.symm ▸ ⟨p, hp, rfl⟩ : φ p ∈ φ '' prism a b ∩ Z₀).2
  have hcoll : IsPrismCollapse (Y' ∪ φ' '' prism a b) Y' k φ' a b :=
    ⟨had, hφ'inj, hY'c, rfl, hcap⟩
  have hint : φ' '' prism a b ⊆ interior Q := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hφ'eq p hp]
    exact P.h_int (hCB p hp)
  -- the support
  let W : Set (Fin m → ℝ) := interior Q ∩ P.g ⁻¹' ball x (3 * r / 4)
  have hWo : IsOpen W :=
    (P.g_pl.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_ball
  have hW : W ∈ 𝓝ˢ (φ' '' prism a b) := by
    refine hWo.mem_nhdsSet.2 fun z hz => ⟨hint hz, ?_⟩
    obtain ⟨p, hp, rfl⟩ := hz
    show P.g (φ' p) ∈ ball x (3 * r / 4)
    rw [hφ'eq p hp, hgh _ (hCB p hp)]
    exact closedBall_subset_ball (by linarith) (hCball ⟨p, hp, rfl⟩)
  have hnotW : ∀ y ∈ closedBall x r ∩ M, y ∉ ball x (3 * r / 4) → P.h y ∉ W := by
    intro y hy hyb hW'
    exact hyb (by have := hW'.2; rwa [Set.mem_preimage, hgh y hy] at this)
  have hinW : ∀ y ∈ closedBall x r ∩ M, y ∈ ball x (3 * r / 4) → P.h y ∈ W := by
    intro y hy hyb
    exact ⟨P.h_int hy, by rw [Set.mem_preimage, hgh y hy]; exact hyb⟩
  -- the neighbourhood function in the chart
  have hψ'P : IsNbhdFn Q Y' (ψ' ∘ P.g) := by
    refine ⟨hψ'.1.comp P.g_pl fun z hz => P.B_sub (P.g_maps hz), fun z hz =>
      hψ'.2.1 _ (P.B_sub (P.g_maps hz)), fun z hz => ?_⟩
    rw [Function.comp_apply, hψ'.2.2 _ (P.B_sub (P.g_maps hz))]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  obtain ⟨ψP, hψP, hψPW, hev⟩ := hS0 m Q _ Y' k φ' a b i₀ (isCell_unitCube m).isCompactPolyhedron
    hcoll hdeg hint W hW _ hψ'P
  -- off `W` the two chart functions agree
  have hagree : ∀ y ∈ closedBall x r ∩ M, y ∉ ball x (3 * r / 4) → ψP (P.h y) = ψ' y := by
    intro y hy hyb
    rw [hψPW _ ⟨P.h_maps (P.ball_sub hy), hnotW y hy hyb⟩, Function.comp_apply, hgh y hy]
  let ψ : (Fin s → ℝ) → ℝ := fun y => if y ∈ closedBall x r then ψP (P.h y) else ψ' y
  have hψin : ∀ y ∈ closedBall x r, ψ y = ψP (P.h y) := fun y hy => by simp only [ψ, hy, ↓reduceIte]
  have hψout : ∀ y ∉ closedBall x r, ψ y = ψ' y := fun y hy => by simp only [ψ, hy, ↓reduceIte]
  have hψ'eq : ∀ y ∈ M, y ∉ ball x (3 * r / 4) → ψ y = ψ' y := fun y hyM hyb => by
    by_cases hy : y ∈ closedBall x r
    · rw [hψin y hy, hagree y ⟨hy, hyM⟩ hyb]
    · exact hψout y hy
  refine ⟨ψ, ⟨isPLOn_ite_closedBall (by linarith : 3 * r / 4 < r)
      (hψP.1.comp (P.h_pl.mono fun y hy => P.ball_sub ⟨hy.2, hy.1⟩)
        fun y hy => P.h_maps (P.ball_sub ⟨hy.2, hy.1⟩)) (hψ'.1.mono sdiff_subset)
      fun y hyM hy hyb => hagree y ⟨hy, hyM⟩ hyb, fun y hyM => ?_, fun y hyM => ?_⟩, ?_⟩
  · by_cases hy : y ∈ closedBall x r
    · rw [hψin y hy]; exact hψP.2.1 _ (P.h_maps (P.ball_sub ⟨hy, hyM⟩))
    · rw [hψout y hy]; exact hψ'.2.1 y hyM
  · by_cases hy : y ∈ closedBall x r
    · rw [hψin y hy, hψP.2.2 _ (P.h_maps (P.ball_sub ⟨hy, hyM⟩))]
      constructor
      · rintro (⟨-, hgz⟩ | ⟨p, hp, hpz⟩)
        · rw [hgh y ⟨hy, hyM⟩] at hgz; exact Or.inl hgz
        · right
          rw [hφ'eq p hp] at hpz
          have := congrArg P.g hpz
          rw [hgh _ (hCB p hp), hgh y ⟨hy, hyM⟩] at this
          exact ⟨p, hp, this⟩
      · rintro (hyZ | ⟨p, hp, rfl⟩)
        · exact Or.inl ⟨P.h_maps (P.ball_sub ⟨hy, hyM⟩), by rw [hgh y ⟨hy, hyM⟩]; exact hyZ⟩
        · exact Or.inr ⟨p, hp, hφ'eq p hp⟩
    · rw [hψout y hy, hψ'.2.2 y hyM]
      refine ⟨Or.inl, ?_⟩
      rintro (hyZ | hyC)
      · exact hyZ
      · exact absurd (closedBall_subset_closedBall (by linarith) (hCball hyC)) hy
  -- the homeomorphism
  filter_upwards [hev] with ε ⟨ΦP, hΦW⟩
  obtain ⟨F₁, G₁, hF₁, hG₁, hF₁e, hG₁e⟩ := ΦP.exists_maps
  have hSS : ∀ z ∈ {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε}, z ∉ W → z ∈ {z | z ∈ Q ∧ ψP z ≤ ε} := fun z hz hzW =>
    ⟨hz.1, by rw [hψPW z ⟨hz.1, hzW⟩]; exact hz.2⟩
  have hF₁fix : ∀ z ∈ {z | z ∈ Q ∧ ψP z ≤ ε}, z ∉ W → F₁ z = z := fun z hz hzW => by
    rw [hF₁e ⟨z, hz⟩]; exact hΦW ⟨z, hz⟩ hzW
  have hF₁W : ∀ z ∈ {z | z ∈ Q ∧ ψP z ≤ ε}, z ∈ W → F₁ z ∈ W := fun z hz hzW => by
    rw [hF₁e ⟨z, hz⟩]; exact ΦP.mem_of_fix hΦW hSS ⟨z, hz⟩ hzW
  have hF₁S : ∀ z ∈ {z | z ∈ Q ∧ ψP z ≤ ε}, F₁ z ∈ {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε} := fun z hz => by rw [hF₁e ⟨z, hz⟩]; exact (ΦP.toHomeomorph _).2
  have hG₁S : ∀ z ∈ {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε}, G₁ z ∈ {z | z ∈ Q ∧ ψP z ≤ ε} := fun z hz => by
    rw [hG₁e ⟨z, hz⟩]; exact (ΦP.toHomeomorph.symm _).2
  have hGF : ∀ z ∈ {z | z ∈ Q ∧ ψP z ≤ ε}, G₁ (F₁ z) = z := fun z hz => by
    have h1 := hG₁e ⟨F₁ z, hF₁S z hz⟩
    have h2 : (⟨F₁ z, hF₁S z hz⟩ : {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε}) = ΦP.toHomeomorph ⟨z, hz⟩ := Subtype.ext (hF₁e ⟨z, hz⟩)
    rw [h1, h2, Homeomorph.symm_apply_apply]
  have hFG : ∀ z ∈ {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε}, F₁ (G₁ z) = z := fun z hz => by
    have h1 := hF₁e ⟨G₁ z, hG₁S z hz⟩
    have h2 : (⟨G₁ z, hG₁S z hz⟩ : {z | z ∈ Q ∧ ψP z ≤ ε}) = ΦP.toHomeomorph.symm ⟨z, hz⟩ :=
      Subtype.ext (hG₁e ⟨z, hz⟩)
    rw [h1, h2, Homeomorph.apply_symm_apply]
  have hG₁fix : ∀ z ∈ {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε}, z ∉ W → G₁ z = z := fun z hz hzW => by
    have := hGF z (hSS z hz hzW)
    rwa [hF₁fix z (hSS z hz hzW) hzW] at this
  have hG₁W : ∀ z ∈ {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε}, z ∈ W → G₁ z ∈ W := fun z hz hzW => by
    by_contra h
    have h1 := hFG z hz
    rw [hF₁fix _ (hG₁S z hz) h] at h1
    rw [h1] at h
    exact h hzW
  set S := {y ∈ M | ψ y ≤ ε}
  set S' := {y ∈ M | ψ' y ≤ ε}
  have hhS : ∀ y ∈ S, y ∈ closedBall x r → P.h y ∈ {z | z ∈ Q ∧ ψP z ≤ ε} := fun y hy hyr =>
    ⟨P.h_maps (P.ball_sub ⟨hyr, hy.1⟩), by rw [← hψin y hyr]; exact hy.2⟩
  have hhS' : ∀ y ∈ S', y ∈ closedBall x r → P.h y ∈ {z | z ∈ Q ∧ (ψ' ∘ P.g) z ≤ ε} := fun y hy hyr =>
    ⟨P.h_maps (P.ball_sub ⟨hyr, hy.1⟩), by
      rw [Function.comp_apply, hgh y ⟨hyr, hy.1⟩]; exact hy.2⟩
  let f : (Fin s → ℝ) → Fin s → ℝ := fun y =>
    if y ∈ closedBall x r then P.g (F₁ (P.h y)) else y
  let f' : (Fin s → ℝ) → Fin s → ℝ := fun y =>
    if y ∈ closedBall x r then P.g (G₁ (P.h y)) else y
  have hfin : ∀ y ∈ closedBall x r, f y = P.g (F₁ (P.h y)) := fun y hy => by simp only [f, hy, ↓reduceIte]
  have hfout : ∀ y ∉ closedBall x r, f y = y := fun y hy => by simp only [f, hy, ↓reduceIte]
  have hf'in : ∀ y ∈ closedBall x r, f' y = P.g (G₁ (P.h y)) := fun y hy => by simp only [f', hy, ↓reduceIte]
  have hf'out : ∀ y ∉ closedBall x r, f' y = y := fun y hy => by simp only [f', hy, ↓reduceIte]
  -- far from the step, both maps are the identity
  have hffar : ∀ y ∈ S, y ∉ ball x (3 * r / 4) → f y = y := fun y hy hyb => by
    by_cases hyr : y ∈ closedBall x r
    · rw [hfin y hyr, hF₁fix _ (hhS y hy hyr) (hnotW y ⟨hyr, hy.1⟩ hyb), hgh y ⟨hyr, hy.1⟩]
    · exact hfout y hyr
  have hf'far : ∀ y ∈ S', y ∉ ball x (3 * r / 4) → f' y = y := fun y hy hyb => by
    by_cases hyr : y ∈ closedBall x r
    · rw [hf'in y hyr, hG₁fix _ (hhS' y hy hyr) (hnotW y ⟨hyr, hy.1⟩ hyb), hgh y ⟨hyr, hy.1⟩]
    · exact hf'out y hyr
  -- near the step, they stay near it
  have hgW : ∀ z ∈ W, P.g z ∈ ball x (3 * r / 4) := fun z hz => hz.2
  have hgQ : ∀ z ∈ Q, P.g z ∈ M := fun z hz => P.B_sub (P.g_maps hz)
  have hhg : ∀ z ∈ Q, P.h (P.g z) = z := fun z hz => P.hg hz
  have hψg : ∀ z ∈ {z | z ∈ Q ∧ ψP z ≤ ε}, ψ (P.g z) ≤ ε := fun z hz => by
    by_cases hgr : P.g z ∈ closedBall x r
    · rw [hψin _ hgr, hhg z hz.1]; exact hz.2
    · rw [hψout _ hgr]
      have hzW : z ∉ W := fun h => hgr (ball_subset_closedBall
        (ball_subset_ball (by linarith) (hgW z h)))
      have := hψPW z ⟨hz.1, hzW⟩
      rw [Function.comp_apply] at this
      rw [← this]; exact hz.2
  have hfS : MapsTo f S S' := fun y hy => by
    by_cases hyr : y ∈ closedBall x r
    · rw [hfin y hyr]
      have hw := hF₁S _ (hhS y hy hyr)
      exact ⟨hgQ _ hw.1, hw.2⟩
    · rw [hfout y hyr]; exact ⟨hy.1, by rw [← hψout y hyr]; exact hy.2⟩
  have hf'S : MapsTo f' S' S := fun y hy => by
    by_cases hyr : y ∈ closedBall x r
    · rw [hf'in y hyr]
      have hw := hG₁S _ (hhS' y hy hyr)
      exact ⟨hgQ _ hw.1, hψg _ hw⟩
    · rw [hf'out y hyr]; exact ⟨hy.1, by rw [hψout y hyr]; exact hy.2⟩
  have hleft : LeftInvOn f' f S := fun y hy => by
    by_cases hyb : y ∈ ball x (3 * r / 4)
    · have hyr : y ∈ closedBall x r :=
        ball_subset_closedBall (ball_subset_ball (by linarith) hyb)
      have hW1 := hF₁W _ (hhS y hy hyr) (hinW y ⟨hyr, hy.1⟩ hyb)
      have hfr : f y ∈ closedBall x r := by
        rw [hfin y hyr]
        exact ball_subset_closedBall (ball_subset_ball (by linarith) (hgW _ hW1))
      rw [hf'in _ hfr, hfin y hyr, hhg _ (hF₁S _ (hhS y hy hyr)).1, hGF _ (hhS y hy hyr),
        hgh y ⟨hyr, hy.1⟩]
    · rw [hffar y hy hyb, hf'far y ⟨hy.1, by rw [← hψ'eq y hy.1 hyb]; exact hy.2⟩ hyb]
  have hright : RightInvOn f' f S' := fun y hy => by
    by_cases hyb : y ∈ ball x (3 * r / 4)
    · have hyr : y ∈ closedBall x r :=
        ball_subset_closedBall (ball_subset_ball (by linarith) hyb)
      have hW1 := hG₁W _ (hhS' y hy hyr) (hinW y ⟨hyr, hy.1⟩ hyb)
      have hfr : f' y ∈ closedBall x r := by
        rw [hf'in y hyr]
        exact ball_subset_closedBall (ball_subset_ball (by linarith) (hgW _ hW1))
      rw [hfin _ hfr, hf'in y hyr, hhg _ (hG₁S _ (hhS' y hy hyr)).1, hFG _ (hhS' y hy hyr),
        hgh y ⟨hyr, hy.1⟩]
    · rw [hf'far y hy hyb, hffar y ⟨hy.1, by rw [hψ'eq y hy.1 hyb]; exact hy.2⟩ hyb]
  have hid : TauCeti.IsPLOn (fun y : Fin s → ℝ => y) univ :=
    (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.id ℝ (Fin s → ℝ)) univ).congr
      fun _ _ => rfl
  have hfPL : TauCeti.IsPLOn f S := by
    refine isPLOn_ite_closedBall (by linarith : 3 * r / 4 < r)
      (P.g_pl.comp (hF₁.comp (P.h_pl.mono fun y hy => P.ball_sub ⟨hy.2, hy.1.1⟩)
        fun y hy => hhS y hy.1 hy.2) fun y hy => (hF₁S _ (hhS y hy.1 hy.2)).1)
      (hid.mono (subset_univ _)) fun y hy hyr hyb => ?_
    have := hffar y hy hyb
    rwa [hfin y hyr] at this
  have hf'PL : TauCeti.IsPLOn f' S' := by
    refine isPLOn_ite_closedBall (by linarith : 3 * r / 4 < r)
      (P.g_pl.comp (hG₁.comp (P.h_pl.mono fun y hy => P.ball_sub ⟨hy.2, hy.1.1⟩)
        fun y hy => hhS' y hy.1 hy.2) fun y hy => (hG₁S _ (hhS' y hy.1 hy.2)).1)
      (hid.mono (subset_univ _)) fun y hy hyr hyb => ?_
    have := hf'far y hy hyb
    rwa [hf'in y hyr] at this
  exact ⟨PLEquiv.ofInverse f f' hfPL hf'PL hfS hf'S hleft hright⟩

end TopComb
