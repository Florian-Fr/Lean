module

public import TopComb.HW.GlobalRelUnknot
public import TopComb.HW.GlobalBall
public import TopComb.HW.LocalEmb
public import TopComb.MW.Global.Completion
public import TopComb.PLTop.PolyBasic

@[expose] public section

/-!
# The ambient move of the nondegenerate cell step

In the cell step of the globalization, the local theorems replace the disks `Nᵢ = σᵢ ∩ f⁻¹β` by new
disks (in the cube coordinates of the ball `β`). For Weber's theorem the new map must stay a PL
map injective on every face of `K` ([Sk06, §8]). The faces `τ ⊋ σᵢ` that enter `β` are carried
along by a PL self-homeomorphism `Φᵢ` of the ball, the identity on its boundary, that moves the old
disk onto the new one (`TopComb.HW.exists_relUnknot_cube`).

* `TopComb.HW.isPiecewiseAffineOn_iUnion`: a map PL on each of finitely many convex polyhedra is PL
  on their union.
* `TopComb.HW.moveMap`: `h' ∘ Φ ∘ h` on `β`, the identity off `β`; it is injective, PL and the
  identity off the interior of `β`.
* `TopComb.HW.movedMap`: the moved map, `moveMap Φᵢ ∘ f` on the points whose support contains
  `σᵢ`, and `f` elsewhere. Since `β` misses the faces that contain no `σᵢ`, on each face of `K` it
  is `moveMap Φᵢ ∘ f` or `f` (`movedMap_eqOn_face`), hence PL and injective on every face.
* `TopComb.HW.exists_move`: the ambient move for a new family of PL embedded disks equal to the
  old ones on the boundary.

## References

* [Sk06] A. Skopenkov, *Embedding and knotting of manifolds in Euclidean spaces*,
  arXiv:math/0604045, §8.
-/

noncomputable section

open Set Metric TopComb TopComb.MW

namespace TopComb.HW

/-! ### Gluing piecewise affine maps -/

/-- A map piecewise affine on each of finitely many convex polyhedra is piecewise affine on their
union. -/
theorem isPiecewiseAffineOn_iUnion {m p : ℕ} {ι : Type*} [Finite ι]
    {V : ι → Set (Fin m → ℝ)} (hV : ∀ i, TauCeti.IsConvexPolyhedron (V i))
    {f : (Fin m → ℝ) → Fin p → ℝ} (hf : ∀ i, TauCeti.IsPiecewiseAffineOn f (V i)) :
    TauCeti.IsPiecewiseAffineOn f (⋃ i, V i) := by
  choose n C A hC hcov heq using fun i => TauCeti.isPiecewiseAffineOn_iff.1 (hf i)
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Σ i, Fin (n i))
    (C := fun k => V k.1 ∩ C k.1 k.2) (A := fun k => A k.1 k.2)
    (fun k => (hV k.1).inter (hC k.1 k.2)) ?_ ?_
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov i hi)
    exact mem_iUnion.2 ⟨⟨i, k⟩, hi, hk⟩
  · rintro ⟨i, k⟩ y ⟨-, hyV, hyC⟩
    exact heq i k ⟨hyV, hyC⟩

/-- A half-space `{y | a y ≤ c}` of a continuous affine functional is a convex polyhedron. -/
theorem isConvexPolyhedron_le_const {m : ℕ} (a : (Fin m → ℝ) →ᴬ[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {y | a y ≤ c} := by
  convert TauCeti.isConvexPolyhedron_setOf_le (a - ContinuousAffineMap.const ℝ _ c) using 2
  simp

/-- A half-space `{y | c ≤ a y}` of a continuous affine functional is a convex polyhedron. -/
theorem isConvexPolyhedron_const_le {m : ℕ} (a : (Fin m → ℝ) →ᴬ[ℝ] ℝ) (c : ℝ) :
    TauCeti.IsConvexPolyhedron {y | c ≤ a y} := by
  convert TauCeti.isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ _ c - a) using 2
  simp

/-- The sets `g ≤ 1` and `g ≥ 1` of a PL function on `ℝ^m` are finite unions of convex
polyhedra. -/
theorem exists_polyhedra_sublevel {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : TauCeti.IsPiecewiseAffineOn g univ) :
    ∃ (n : ℕ) (P Q : Fin n → Set (Fin m → ℝ)), (∀ k, TauCeti.IsConvexPolyhedron (P k)) ∧
      (∀ k, TauCeti.IsConvexPolyhedron (Q k)) ∧ {y | g y ≤ 1} = ⋃ k, P k ∧
      {y | 1 ≤ g y} = ⋃ k, Q k := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hg
  have hgA : ∀ k, ∀ y ∈ C k, g y = A k y := fun k y hy => heq k ⟨mem_univ y, hy⟩
  refine ⟨n, fun k => C k ∩ {y | (A k : (Fin m → ℝ) →ᴬ[ℝ] ℝ) y ≤ 1},
    fun k => C k ∩ {y | 1 ≤ (A k : (Fin m → ℝ) →ᴬ[ℝ] ℝ) y},
    fun k => (hC k).inter (isConvexPolyhedron_le_const _ _),
    fun k => (hC k).inter (isConvexPolyhedron_const_le _ _), ?_, ?_⟩
  · ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov (mem_univ y))
      exact ⟨k, hk, by rw [← hgA k y hk]; exact hy⟩
    · rintro ⟨k, hk, hy⟩
      rw [hgA k y hk]; exact hy
  · ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov (mem_univ y))
      exact ⟨k, hk, by rw [← hgA k y hk]; exact hy⟩
    · rintro ⟨k, hk, hy⟩
      rw [hgA k y hk]; exact hy

/-! ### The move of the ball -/

/-- **The ambient move**: `h' ∘ Φ ∘ h` on `β`, the identity off `β`. -/
def moveMap {d : ℕ} (β : Set (Fin d → ℝ)) (h h' Φ : (Fin d → ℝ) → Fin d → ℝ) (y : Fin d → ℝ) :
    Fin d → ℝ :=
  open Classical in if y ∈ β then h' (Φ (h y)) else y

variable {N r d : ℕ} {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {σ : Fin r → Finset (Fin (N + 1))}

/-- Hypotheses on the self-map `Φ` of the cube: PL, a bijection of the cube (with inverse `Φ'`),
the identity on the boundary sphere. -/
structure IsCubeMove {d : ℕ} (Φ : (Fin d → ℝ) → Fin d → ℝ) : Prop where
  pl : TauCeti.IsPiecewiseAffineOn Φ (Cube d)
  mapsTo : MapsTo Φ (Cube d) (Cube d)
  injOn : InjOn Φ (Cube d)
  fix : ∀ y ∈ sphere (0 : Fin d → ℝ) 1, Φ y = y

theorem isCubeMove_id {d : ℕ} : IsCubeMove (id : (Fin d → ℝ) → Fin d → ℝ) :=
  ⟨(isPiecewiseAffineOn_affineMap (AffineMap.id ℝ (Fin d → ℝ)) _).congr fun _ _ => rfl,
    fun _ hy => hy, injOn_id _, fun _ _ => rfl⟩

namespace IsCubeMove

variable {Φ : (Fin d → ℝ) → Fin d → ℝ} (hΦ : IsCubeMove Φ) (D : BallData K f σ)
include hΦ

theorem moveMap_of_not_mem_interior {y : Fin d → ℝ} (hy : y ∉ interior D.β) :
    moveMap D.β D.h D.h' Φ y = y := by
  unfold moveMap
  split_ifs with hβ
  · have hm := D.h_mapsTo hβ
    have h1 : ‖D.h y‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hm)
      (not_lt.1 fun hlt => hy ((D.h_lt y hβ).1 hlt))
    rw [hΦ.fix _ (mem_sphere_zero_iff_norm.2 h1), D.h'_h y hβ]
  · rfl

theorem moveMap_mem {y : Fin d → ℝ} (hy : y ∈ D.β) : moveMap D.β D.h D.h' Φ y ∈ D.β := by
  simp only [moveMap, hy, ↓reduceIte]
  exact D.h'_mapsTo (hΦ.mapsTo (D.h_mapsTo hy))

theorem moveMap_injective : Function.Injective (moveMap D.β D.h D.h' Φ) := by
  intro y y' e
  by_cases hy : y ∈ D.β <;> by_cases hy' : y' ∈ D.β
  · simp only [moveMap, hy, hy', ↓reduceIte] at e
    have h1 := D.h'_injOn (hΦ.mapsTo (D.h_mapsTo hy)) (hΦ.mapsTo (D.h_mapsTo hy')) e
    have h2 := hΦ.injOn (D.h_mapsTo hy) (D.h_mapsTo hy') h1
    exact D.h_injOn hy hy' h2
  · have := hΦ.moveMap_mem D hy
    rw [e] at this
    simp only [moveMap, hy', ↓reduceIte] at this
  · have := hΦ.moveMap_mem D hy'
    rw [← e] at this
    simp only [moveMap, hy, ↓reduceIte] at this
  · simpa only [moveMap, hy, hy', ↓reduceIte] using e

/-- The move is piecewise affine on the whole space, when `β` is the sublevel set `γ(y - q) ≤ 1`
of a PL gauge and the charts are PL. -/
theorem moveMap_pl (hh : TauCeti.IsPiecewiseAffineOn D.h D.β)
    (hh' : TauCeti.IsPiecewiseAffineOn D.h' (Cube d)) {γ : (Fin d → ℝ) → ℝ}
    (hγ : TauCeti.IsPiecewiseAffineOn γ univ) (hβ : ∀ y, y ∈ D.β ↔ γ (y - D.q) ≤ 1)
    (hint : ∀ y, y ∈ interior D.β ↔ γ (y - D.q) < 1) :
    TauCeti.IsPiecewiseAffineOn (moveMap D.β D.h D.h' Φ) univ := by
  have ht : TauCeti.IsPiecewiseAffineOn (fun y : Fin d → ℝ => y - D.q) univ :=
    (isPiecewiseAffineOn_affineMap (AffineMap.id ℝ (Fin d → ℝ) -
      AffineMap.const ℝ (Fin d → ℝ) D.q) _).congr fun y _ => by simp
  have hγ' : TauCeti.IsPiecewiseAffineOn (fun y => γ (y - D.q)) univ :=
    hγ.comp ht (mapsTo_univ _ _)
  obtain ⟨n, P, Q, hP, hQ, hPe, hQe⟩ := exists_polyhedra_sublevel hγ'
  have hin : TauCeti.IsPiecewiseAffineOn (moveMap D.β D.h D.h' Φ) D.β := by
    have h1 : TauCeti.IsPiecewiseAffineOn (fun y => D.h' (Φ (D.h y))) D.β :=
      hh'.comp (hΦ.pl.comp hh D.h_mapsTo) fun y hy => hΦ.mapsTo (D.h_mapsTo hy)
    exact h1.congr fun y hy => by simp only [moveMap, hy, ↓reduceIte]
  have hout : TauCeti.IsPiecewiseAffineOn (moveMap D.β D.h D.h' Φ) {y | 1 ≤ γ (y - D.q)} :=
    (isPiecewiseAffineOn_affineMap (AffineMap.id ℝ (Fin d → ℝ)) _).congr fun y hy =>
      hΦ.moveMap_of_not_mem_interior D fun hi => by
        have := (hint y).1 hi
        have hy' : 1 ≤ γ (y - D.q) := hy
        linarith
  have hcov : (univ : Set (Fin d → ℝ)) = ⋃ k : Fin n ⊕ Fin n, Sum.elim P Q k := by
    ext y
    simp only [mem_univ, true_iff, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    rcases le_total (γ (y - D.q)) 1 with h | h
    · have : y ∈ ⋃ k, P k := hPe ▸ h
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact Or.inl ⟨k, hk⟩
    · have : y ∈ ⋃ k, Q k := hQe ▸ h
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact Or.inr ⟨k, hk⟩
  rw [hcov]
  refine isPiecewiseAffineOn_iUnion (fun k => ?_) fun k => ?_
  · rcases k with k | k
    · exact hP k
    · exact hQ k
  · rcases k with k | k
    · refine hin.mono fun y hy => (hβ y).2 ?_
      have : y ∈ ⋃ k, P k := mem_iUnion.2 ⟨k, hy⟩
      rw [← hPe] at this; exact this
    · refine hout.mono fun y hy => ?_
      have : y ∈ ⋃ k, Q k := mem_iUnion.2 ⟨k, hy⟩
      rw [← hQe] at this; exact this

end IsCubeMove

/-! ### The moved map -/

/-- **The moved map**: `moveMap Φᵢ ∘ f` at the points whose support contains `σᵢ`, `f` elsewhere. -/
def movedMap (D : BallData K f σ) (Φ : Fin r → (Fin d → ℝ) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) :
    Fin d → ℝ :=
  open Classical in
  if hx : ∃ i, σ i ⊆ supp x then moveMap D.β D.h D.h' (Φ hx.choose) (f x) else f x

section Moved

variable (D : BallData K f σ) {Φ : Fin r → (Fin d → ℝ) → Fin d → ℝ}

theorem supp_mem_faces {τ : Finset (Fin (N + 1))} (hτ : τ ∈ K.faces) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face τ) : supp x ∈ K.faces :=
  K.down_closed _ hτ _ hx.2 (supp_nonempty_of_mem_Simplex hx.1)

/-- A point of `|K|` with image in `β` has a support containing some `σᵢ` (`BallData.away`). -/
theorem exists_subset_supp {τ : Finset (Fin (N + 1))} (hτ : τ ∈ K.faces) {x : Fin (N + 1) → ℝ}
    (hx : x ∈ face τ) (hfx : f x ∈ D.β) : ∃ i, σ i ⊆ supp x := by
  by_contra hne
  push Not at hne
  exact D.away _ (supp_mem_faces hτ hx) hne x ⟨hx.1, subset_rfl⟩ hfx

theorem movedMap_of_not_mem (hΦ : ∀ i, IsCubeMove (Φ i)) {x : Fin (N + 1) → ℝ}
    (hfx : f x ∉ interior D.β) : movedMap D Φ x = f x := by
  unfold movedMap
  split_ifs with h
  · exact (hΦ _).moveMap_of_not_mem_interior D hfx
  · rfl

theorem movedMap_mem (hΦ : ∀ i, IsCubeMove (Φ i)) {x : Fin (N + 1) → ℝ} (hfx : f x ∈ D.β) :
    movedMap D Φ x ∈ D.β := by
  unfold movedMap
  split_ifs with h
  · exact (hΦ _).moveMap_mem D hfx
  · exact hfx

/-- On a face of `K` containing `σᵢ`, the moved map is `moveMap Φᵢ ∘ f`. -/
theorem movedMap_eqOn_face (hΦ : ∀ i, IsCubeMove (Φ i))
    (huniq : ∀ i j, i ≠ j → ∀ τ ∈ K.faces, σ i ⊆ τ → σ j ⊆ τ → EqOn (Φ i) (Φ j) (Cube d))
    {τ : Finset (Fin (N + 1))} (hτ : τ ∈ K.faces) {i : Fin r} (hi : σ i ⊆ τ) :
    EqOn (movedMap D Φ) (fun x => moveMap D.β D.h D.h' (Φ i) (f x)) (face τ) := by
  intro x hx
  show movedMap D Φ x = moveMap D.β D.h D.h' (Φ i) (f x)
  by_cases hfx : f x ∈ D.β
  · have hex := exists_subset_supp D hτ hx hfx
    simp only [movedMap, hex, ↓reduceDIte, moveMap, hfx, ↓reduceIte]
    set j := hex.choose
    have hj : σ j ⊆ supp x := hex.choose_spec
    by_cases hij : j = i
    · rw [hij]
    · rw [huniq j i hij τ hτ (hj.trans hx.2) hi (D.h_mapsTo hfx)]
  · have hfx' : f x ∉ interior D.β := fun h => hfx (interior_subset h)
    rw [movedMap_of_not_mem D hΦ hfx', (hΦ i).moveMap_of_not_mem_interior D hfx']

/-- On a face of `K` containing no `σᵢ`, the moved map is `f`. -/
theorem movedMap_eqOn_face_of_forall (hΦ : ∀ i, IsCubeMove (Φ i))
    {τ : Finset (Fin (N + 1))} (hτ : τ ∈ K.faces) (hno : ∀ i, ¬ σ i ⊆ τ) :
    EqOn (movedMap D Φ) f (face τ) := fun x hx =>
  movedMap_of_not_mem D hΦ fun h => D.away τ hτ hno x hx (interior_subset h)

/-- The moved map is PL on `|K|` and injective on every face of `K`, if `f` is. -/
theorem movedMap_isPLOn_injOn (hΦ : ∀ i, IsCubeMove (Φ i))
    (huniq : ∀ i j, i ≠ j → ∀ τ ∈ K.faces, σ i ⊆ τ → σ j ⊆ τ → EqOn (Φ i) (Φ j) (Cube d))
    (hh : TauCeti.IsPiecewiseAffineOn D.h D.β) (hh' : TauCeti.IsPiecewiseAffineOn D.h' (Cube d))
    {γ : (Fin d → ℝ) → ℝ} (hγ : TauCeti.IsPiecewiseAffineOn γ univ)
    (hβ : ∀ y, y ∈ D.β ↔ γ (y - D.q) ≤ 1) (hint : ∀ y, y ∈ interior D.β ↔ γ (y - D.q) < 1)
    (hf : IsPLOn K f) (hinj : ∀ τ ∈ K.faces, InjOn f (face τ)) :
    IsPLOn K (movedMap D Φ) ∧ ∀ τ ∈ K.faces, InjOn (movedMap D Φ) (face τ) := by
  classical
  have hfPA : TauCeti.IsPiecewiseAffineOn f K.space := hf.isPiecewiseAffineOn
  have hface : ∀ τ ∈ K.faces, TauCeti.IsPiecewiseAffineOn (movedMap D Φ) (face τ) ∧
      InjOn (movedMap D Φ) (face τ) := by
    intro τ hτ
    have hfτ : TauCeti.IsPiecewiseAffineOn f (face τ) := hfPA.mono (K.face_subset_space hτ)
    by_cases hex : ∃ i, σ i ⊆ τ
    · obtain ⟨i, hi⟩ := hex
      have he := movedMap_eqOn_face D hΦ huniq hτ hi
      refine ⟨(((hΦ i).moveMap_pl D hh hh' hγ hβ hint).comp hfτ (mapsTo_univ _ _)).congr he, ?_⟩
      intro x hx y hy e
      rw [he hx, he hy] at e
      exact hinj τ hτ hx hy ((hΦ i).moveMap_injective D e)
    · push Not at hex
      have he := movedMap_eqOn_face_of_forall D hΦ hτ hex
      exact ⟨hfτ.congr he, (hinj τ hτ).congr he.symm⟩
  refine ⟨isPLOn_of_isPiecewiseAffineOn ?_, fun τ hτ => (hface τ hτ).2⟩
  have hfin : Finite K.faces := K.faces.toFinite.to_subtype
  have hsp : K.space = ⋃ τ : K.faces, face (τ : Finset (Fin (N + 1))) := by
    rw [K.space_eq_biUnion, biUnion_eq_iUnion]
  rw [hsp]
  exact isPiecewiseAffineOn_iUnion (fun τ => isConvexPolyhedron_face _)
    fun τ => (hface τ τ.2).1

end Moved

/-! ### The ambient move for a new family of disks -/

/-- Relative PL unknotting in the cube `[-1,1]^d` (`TopComb.HW.exists_relUnknot_cube` with the
target written as `Fin d`): two proper PL embeddings of `[-1,1]^p` (`1 ≤ p`, `p + 3 ≤ d`) that agree
on the boundary differ by a cube move. -/
theorem exists_cubeMove {p d : ℕ} (hp : 0 < p) (hpd : p + 3 ≤ d)
    {φ ψ : (Fin p → ℝ) → Fin d → ℝ} (hφ : R2.IsProperMap φ) (hψ : R2.IsProperMap ψ)
    (hφpl : TauCeti.IsPiecewiseAffineOn φ (closedBall 0 1))
    (hψpl : TauCeti.IsPiecewiseAffineOn ψ (closedBall 0 1))
    (hφi : InjOn φ (closedBall 0 1)) (hψi : InjOn ψ (closedBall 0 1))
    (hb : EqOn φ ψ (sphere 0 1)) :
    ∃ Φ : (Fin d → ℝ) → Fin d → ℝ, IsCubeMove Φ ∧ ∀ u ∈ Cube p, Φ (φ u) = ψ u := by
  obtain ⟨c, rfl⟩ : ∃ c, d = p + c := ⟨d - p, by omega⟩
  obtain ⟨Φ, Φ', hΦ, -, hΦm, -, hΦl, -, hΦfix, hΦφ⟩ :=
    exists_relUnknot_cube hp (by omega) hφ hψ hφpl hψpl hφi hψi hb
  exact ⟨Φ, ⟨hΦ, hΦm, hΦl.injOn, hΦfix⟩, hΦφ⟩

/-- **The ambient move.** Let `L` be a proper family of PL embeddings of the cubes, equal to the
family `F = h ∘ f ∘ g` of the Ball data on the boundary, and either equal to `F` or such that every
`σᵢ` has positive dimension and no face of `K` contains two of them. Then there is a PL map `f₁`,
injective on every face if `f` is, equal to `f` off `int β`, mapping `f⁻¹β` into `β`, and equal to
`h' ∘ Lᵢ ∘ g'ᵢ` on the disks `Nᵢ`. -/
theorem exists_move (D : BallData K f σ) (hh : TauCeti.IsPiecewiseAffineOn D.h D.β)
    (hh' : TauCeti.IsPiecewiseAffineOn D.h' (Cube d)) {γ : (Fin d → ℝ) → ℝ}
    (hγ : TauCeti.IsPiecewiseAffineOn γ univ) (hβ : ∀ y, y ∈ D.β ↔ γ (y - D.q) ≤ 1)
    (hint : ∀ y, y ∈ interior D.β ↔ γ (y - D.q) < 1)
    (hf : IsPLOn K f) (hinj : ∀ τ ∈ K.faces, InjOn f (face τ)) (hσK : ∀ i, σ i ∈ K.faces)
    (hcod : ∀ i, dims σ i + 3 ≤ d) (L : CubeFamily r d (dims σ)) (hLp : IsProperFamily L)
    (hLe : FamilyClass.emb r d (dims σ) L) (hLb : ∀ i, EqOn (L i) (D.family i) (sphere 0 1))
    (hcase : (∀ i, EqOn (L i) (D.family i) (Cube (dims σ i))) ∨
      ((∀ i, 0 < dims σ i) ∧ ∀ i j, i ≠ j → ∀ τ ∈ K.faces, σ i ⊆ τ → ¬ σ j ⊆ τ)) :
    ∃ f₁ : (Fin (N + 1) → ℝ) → Fin d → ℝ, IsPLOn K f₁ ∧ (∀ τ ∈ K.faces, InjOn f₁ (face τ)) ∧
      (∀ x, f x ∉ interior D.β → f₁ x = f x) ∧ (∀ x, f x ∈ D.β → f₁ x ∈ D.β) ∧
      ∀ i, ∀ x ∈ D.Nset i, f₁ x = D.h' (L i (D.g' i x)) := by
  have hfc : ∀ i, ContinuousOn f (face (σ i)) := fun i =>
    hf.isPiecewiseAffineOn.continuousOn.mono (K.face_subset_space (hσK i))
  have hFp := D.family_isProper hfc
  rcases hcase with hcase | ⟨hpos, hsep⟩
  · refine ⟨f, hf, hinj, fun _ _ => rfl, fun _ h => h, fun i x hx => ?_⟩
    rw [hcase i (D.g'_mapsTo i hx), D.family_g' hx, D.h'_h _ hx.2]
  · have hΦ : ∀ i, ∃ Φ : (Fin d → ℝ) → Fin d → ℝ, IsCubeMove Φ ∧
        ∀ u ∈ Cube (dims σ i), Φ (D.family i u) = L i u := fun i =>
      exists_cubeMove (hpos i) (hcod i) (hFp i) (hLp i) (D.pl i) (hLe i).1 (D.family_injOn i)
        (hLe i).2 fun u hu => (hLb i hu).symm
    choose Φ hΦm hΦL using hΦ
    have huniq : ∀ i j, i ≠ j → ∀ τ ∈ K.faces, σ i ⊆ τ → σ j ⊆ τ →
        EqOn (Φ i) (Φ j) (Cube d) := fun i j hij τ hτ hi hj => absurd hj (hsep i j hij τ hτ hi)
    obtain ⟨hpl, hinj'⟩ := movedMap_isPLOn_injOn D hΦm huniq hh hh' hγ hβ hint hf hinj
    refine ⟨movedMap D Φ, hpl, hinj', fun x hx => movedMap_of_not_mem D hΦm hx,
      fun x hx => movedMap_mem D hΦm hx, fun i x hx => ?_⟩
    rw [movedMap_eqOn_face D hΦm huniq (hσK i) subset_rfl hx.1]
    simp only [moveMap, hx.2, ↓reduceIte]
    rw [← D.family_g' hx, hΦL i _ (D.g'_mapsTo i hx)]

end TopComb.HW
