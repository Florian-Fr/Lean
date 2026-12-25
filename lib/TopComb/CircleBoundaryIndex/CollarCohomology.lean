module

public import TopComb.CircleBoundaryIndex.OpenCollars
public import TopComb.CircleBoundaryIndex.GluedIndex
public import TopComb.FramedManifolds.TopClass
public import TopComb.FramedManifolds.PathPairs

@[expose] public section

/-!
# The index of a manifold glued along collars

* `TopComb.OpenCollar.exists_cupIndex_eq_add`: the index of a union of two spaces with collared ends
  over `S`, where `Hᵐ⁻¹(S; ℝ) = Hᵐ(S; ℝ) = 0`, is the sum of the indices of the pairs
  `(X₁, {f₁ < ε})` and `(X₂, {f₂ < ε})`, for functionals with opposite boundary values;
* `TopComb.ClosedCollar`: collars `[0, ε) × S → W` of a closed subspace;
* `TopComb.ClosedCollar.bijective_pairPull_squeeze`: the pair `(W, S)` has the cohomology of the
  pair `(X, {f < ε})`, `X = W ∖ S`.
-/

noncomputable section

open Set Function Topology TauCeti
open TopComb.SimplexCochains TopComb.FramedManifolds

namespace TopComb

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]

/-- **Excision** for an open embedding `e : X → Y` and an open subset `V` of `Y` with
`Y = e(X) ∪ V`. -/
theorem bijective_pairPull_of_union {k : Type} [CommRing k] {Y : Type} [TopologicalSpace Y]
    {e : C(X, Y)} (he : IsOpenEmbedding e) {V : Set Y} (hV : IsOpen V)
    (hc : ∀ z, z ∈ range e ∨ z ∈ V) {A : Set X} (hA : ∀ x, e x ∈ V ↔ x ∈ A) (n : ℕ) :
    Bijective (pairPull (k := k) e (A := A) (B := V) (fun x hx ↦ (hA x).2 hx) n) := by
  obtain ⟨K, rfl⟩ : ∃ K, V = Kᶜ := ⟨Vᶜ, (compl_compl V).symm⟩
  exact bijective_pairPull_of_isOpenEmbedding he (isOpen_compl_iff.1 hV)
    (fun z hz ↦ (hc z).resolve_right (not_not.2 hz)) _ (fun x hx ↦ (hA x).1 hx) n

theorem bijective_pairPull_of_comp {k : Type} [CommRing k] {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)}
    (hf : MapsTo f A B) (hg : MapsTo g B C) (n : ℕ) (h₁ : Bijective (pairPull (k := k) g hg n))
    (h₂ : Bijective (pairPull (k := k) (g.comp f) (hg.comp hf) n)) :
    Bijective (pairPull (k := k) f hf n) := by
  have h3 : ⇑(pairPull (k := k) (g.comp f) (hg.comp hf) n) =
      pairPull (k := k) f hf n ∘ pairPull (k := k) g hg n :=
    funext fun a ↦ (pairPull_pairPull f hf g hg n a).symm
  rw [h3] at h₂
  exact (Bijective.of_comp_iff _ h₁).1 h₂

namespace OpenCollar

variable (c : OpenCollar X S)

/-- The projection of the collar as a map to `S`. -/
def projCollar : C(c.collarSet, S) := ⟨fun x ↦ c.proj x, c.continuousOn_proj.domRestrict⟩

/-- The slice as a map to the collar. -/
def sliceCollar : C(S, c.collarSet) := ⟨fun y ↦ ⟨c.slice y, c.slice_mem y⟩, by fun_prop⟩

theorem projCollar_comp_sliceCollar : c.projCollar.comp c.sliceCollar = .id S :=
  ContinuousMap.ext fun y ↦ c.proj_param _ y (half_pos c.size_pos) (half_lt_self c.size_pos)

/-- The collar is homotopy equivalent to `S`. -/
theorem bijective_absPull_sliceCollar {k : Type} [Field k] (n : ℕ) :
    Bijective (absPull (k := k) c.sliceCollar n) := by
  let f := c.sliceCollar
  let g := c.projCollar
  have h1 : g.comp f = .id S := c.projCollar_comp_sliceCollar
  have h2 : ∀ (t : unitInterval) (x : c.collarSet),
      0 < (1 - (t : ℝ)) * (c.size / 2) + t * c.dist x ∧
        (1 - (t : ℝ)) * (c.size / 2) + t * c.dist x < c.size := fun t x ↦ by
    have a := c.dist_pos x
    have b : c.dist x < c.size := x.2
    have t0 := t.2.1
    have t1 := t.2.2
    have e := c.size_pos
    constructor <;> nlinarith
  let H : (f.comp g).Homotopy (.id c.collarSet) :=
    { toFun := fun p ↦ ⟨c.param ((1 - (p.1 : ℝ)) * (c.size / 2) + p.1 * c.dist p.2, c.proj p.2),
        c.param_mem _ (h2 _ _).1 (h2 _ _).2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (c.continuousOn_param.comp_continuous ?_ fun p ↦ h2 _ _) _
        have := c.continuous_dist
        exact (by fun_prop : Continuous _).prodMk (g.continuous.comp continuous_snd)
      map_zero_left := fun x ↦ Subtype.ext (by simp [f, g]; rfl)
      map_one_left := fun x ↦ Subtype.ext (by simpa using c.param_dist x x.2) }
  exact bijective_absPull_of_homotopyEquiv (k := k) (⟨f, g, h1 ▸ .refl _, ⟨H⟩⟩ :
    ContinuousMap.HomotopyEquiv S c.collarSet) n

theorem subsingleton_collarSet {k : Type} [Field k] {n : ℕ} (h : Subsingleton (AbsH k S n)) :
    Subsingleton (AbsH k c.collarSet n) :=
  (c.bijective_absPull_sliceCollar n).1.subsingleton

variable {X₁ X₂ Y : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]

/-- **The index of a union with collared ends.** Let `Y = X₁ ∪ X₂` be glued along the necks of open
collars over `S`, and let `Hᵐ⁻¹(S; ℝ) = Hᵐ(S; ℝ) = 0`. If functionals on `H²ᵐ(X₁, {f₁ < ε}; ℝ)` and
`H²ᵐ(X₂, {f₂ < ε}; ℝ)` have opposite boundary values on `S`, then the sum of their indices is the
index of `Y` with respect to one functional on `H²ᵐ(Y; ℝ)`. -/
theorem exists_cupIndex_eq_add {c₁ : OpenCollar X₁ S} {c₂ : OpenCollar X₂ S}
    {h : c₁.size = c₂.size} {s₁ : X₁ → Y} {s₂ : X₂ → Y} (o₁ : IsOpenEmbedding s₁)
    (o₂ : IsOpenEmbedding s₂) (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ c₁.collarSet ∧ c₁.neck c₂ h x = y)
    {i m n : ℕ} (him : i + 1 = m) (hm : m + m = n + 1) [FiniteDimensional ℝ (AbsH ℝ Y m)]
    (S₁ : Subsingleton (AbsH ℝ S i)) (S₂ : Subsingleton (AbsH ℝ S m))
    {ν₁ : PairH ℝ X₁ c₁.collarSet (n + 1) →ₗ[ℝ] ℝ} {ν₂ : PairH ℝ X₂ c₂.collarSet (n + 1) →ₗ[ℝ] ℝ}
    {v₁ v₂ : (Sing (TopCat.of S) n → ℝ) → ℝ} (hν₁ : HasBoundaryValue ν₁ c₁.slice v₁)
    (hν₂ : HasBoundaryValue ν₂ c₂.slice v₂) (hv : ∀ φ, IsCocycle φ → v₁ φ + v₂ φ = 0) :
    ∃ μ : AbsH ℝ Y (n + 1) →ₗ[ℝ] ℝ,
      cupIndex hm μ = pairIndex c₁.collarSet hm ν₁ + pairIndex c₂.collarSet hm ν₂ := by
  have m₁ : ∀ x, s₁ x ∈ range s₂ ↔ x ∈ c₁.collarSet := fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ ((hs x y).1 hy.symm).1, fun hx ↦ ⟨_, ((hs x _).2 ⟨hx, rfl⟩).symm⟩⟩
  have m₂ : ∀ y, s₂ y ∈ range s₁ ↔ y ∈ c₂.collarSet := fun y ↦ by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨h1, rfl⟩ := (hs x y).1 hx
      exact (c₁.neck c₂ h).map_source h1
    · intro hy
      exact ⟨(c₁.neck c₂ h).symm y, (hs _ _).2 ⟨(c₁.neck c₂ h).map_target hy,
        (c₁.neck c₂ h).right_inv hy⟩⟩
  have hUV : range s₁ ∪ range s₂ = univ := eq_univ_of_forall hc
  let e : c₁.collarSet ≃ₜ (range s₁ ∩ range s₂ : Set Y) :=
    (o₁.isEmbedding.homeomorphImage c₁.collarSet).trans (Homeomorph.setCongr (by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, (m₁ x).2 hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, (m₁ x).1 hx, rfl⟩))
  have hsub : ∀ {j : ℕ}, Subsingleton (AbsH ℝ S j) →
      Subsingleton (AbsH ℝ (range s₁ ∩ range s₂ : Set Y) j) := fun {j} hj ↦ by
    have := c₁.subsingleton_collarSet hj
    exact (bijective_absPull_homeomorph (k := ℝ) e j).1.subsingleton
  have hb := bijective_toAbs_coprod (k := ℝ) o₁.isOpen_range o₂.isOpen_range hUV him (hsub S₁)
    (hsub S₂)
  have b₁ : Bijective (pairPull (k := ℝ) (⟨s₁, o₁.continuous⟩ : C(X₁, Y))
      (A := c₁.collarSet) (B := range s₂) (fun x hx ↦ (m₁ x).2 hx) m) :=
    bijective_pairPull_of_union (e := ⟨s₁, o₁.continuous⟩) o₁ o₂.isOpen_range hc m₁ m
  have b₂ : Bijective (pairPull (k := ℝ) (⟨s₂, o₂.continuous⟩ : C(X₂, Y))
      (A := c₂.collarSet) (B := range s₁) (fun x hx ↦ (m₂ x).2 hx) m) :=
    bijective_pairPull_of_union (e := ⟨s₂, o₂.continuous⟩) o₂ o₁.isOpen_range
      (fun z ↦ (hc z).symm) m₂ m
  exact FramedManifolds.exists_cupIndex_eq_add o₁.isOpen_range o₂.isOpen_range hUV hm hb
    ⟨s₁, o₁.continuous⟩ (fun x hx ↦ (m₁ x).2 hx) mem_range_self
    ⟨s₂, o₂.continuous⟩ (fun x hx ↦ (m₂ x).2 hx) mem_range_self b₁ b₂ c₁.slice c₂.slice
    (fun y ↦ (hs _ _).2 ⟨c₁.slice_mem y, c₁.neck_slice c₂ h y⟩) c₁.slice_mem hν₁ hν₂ hv

end OpenCollar

/-- **A closed collar** of `W` over `S`: a homeomorphism of an open subset `{f < ε}` of `W` onto
`[0, ε) × S`. -/
structure ClosedCollar (W S : Type) [TopologicalSpace W] [TopologicalSpace S] where
  /-- the distance from the boundary -/
  dist : W → ℝ
  /-- the projection of the collar -/
  proj : W → S
  /-- the length of the collar -/
  size : ℝ
  /-- the collar -/
  param : ℝ × S → W
  continuous_dist : Continuous dist
  dist_nonneg : ∀ x, 0 ≤ dist x
  size_pos : 0 < size
  continuousOn_proj : ContinuousOn proj {x | dist x < size}
  continuousOn_param : ContinuousOn param {q | 0 ≤ q.1 ∧ q.1 < size}
  dist_param : ∀ t y, 0 ≤ t → t < size → dist (param (t, y)) = t
  proj_param : ∀ t y, 0 ≤ t → t < size → proj (param (t, y)) = y
  param_dist : ∀ x, dist x < size → param (dist x, proj x) = x

namespace ClosedCollar

variable {W : Type} [TopologicalSpace W] (c : ClosedCollar W S)

/-- A shorter collar. -/
def shrink {ε : ℝ} (hε : 0 < ε) (h : ε ≤ c.size) : ClosedCollar W S where
  __ := c
  size := ε
  size_pos := hε
  continuousOn_proj := c.continuousOn_proj.mono fun _ hx ↦ lt_of_lt_of_le hx h
  continuousOn_param := c.continuousOn_param.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_le h⟩
  dist_param t y ht ht' := c.dist_param t y ht (ht'.trans_le h)
  proj_param t y ht ht' := c.proj_param t y ht (ht'.trans_le h)
  param_dist x hx := c.param_dist x (hx.trans_le h)

/-- The boundary `{f = 0}`. -/
def boundary : Set W := {x | c.dist x = 0}

/-- The inclusion `y ↦ (0, y)` of the boundary. -/
def incl : C(S, W) where
  toFun y := c.param (0, y)
  continuous_toFun := c.continuousOn_param.comp_continuous (by fun_prop)
    fun _ ↦ ⟨le_rfl, c.size_pos⟩

/-- The homotopy `(s, (t, y)) ↦ (max t (s ε / 2), y)` that pushes the boundary into the interior. -/
def pushIn (p : unitInterval × W) : W :=
  open Classical in if c.dist p.2 ≤ c.size / 2 then
    c.param (max (c.dist p.2) (p.1 * (c.size / 2)), c.proj p.2) else p.2

theorem pushIn_bounds (s : unitInterval) {x : W} (hx : c.dist x ≤ c.size / 2) :
    0 ≤ max (c.dist x) (s * (c.size / 2)) ∧ max (c.dist x) (s * (c.size / 2)) < c.size := by
  have := c.size_pos
  have h1 := s.2.1
  have h2 := s.2.2
  exact ⟨le_max_of_le_left (c.dist_nonneg x), max_lt (by linarith) (by nlinarith)⟩

theorem pushIn_of_le (s : unitInterval) {x : W} (hx : c.dist x ≤ c.size / 2) :
    c.pushIn (s, x) = c.param (max (c.dist x) (s * (c.size / 2)), c.proj x) := by
  classical exact ite_eq_left hx

theorem pushIn_of_ge (s : unitInterval) {x : W} (hx : c.size / 2 ≤ c.dist x) :
    c.pushIn (s, x) = x := by
  classical
  by_cases h : c.dist x ≤ c.size / 2
  · have h1 : s * (c.size / 2) ≤ c.dist x :=
      le_trans (mul_le_of_le_one_left (half_pos c.size_pos).le s.2.2) hx
    rw [c.pushIn_of_le s h, max_eq_left h1]
    exact c.param_dist x (h.trans_lt (half_lt_self c.size_pos))
  · exact ite_eq_right h

theorem dist_pushIn (s : unitInterval) (x : W) :
    c.dist (c.pushIn (s, x)) = max (c.dist x) (s * (c.size / 2)) := by
  rcases le_total (c.dist x) (c.size / 2) with h | h
  · rw [c.pushIn_of_le s h]
    exact c.dist_param _ _ (c.pushIn_bounds s h).1 (c.pushIn_bounds s h).2
  · rw [c.pushIn_of_ge s h, max_eq_left]
    exact le_trans (mul_le_of_le_one_left (half_pos c.size_pos).le s.2.2) h

theorem continuous_pushIn : Continuous c.pushIn := by
  have hd := c.continuous_dist
  have h1 : IsClosed {p : unitInterval × W | c.dist p.2 ≤ c.size / 2} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {p : unitInterval × W | c.size / 2 ≤ c.dist p.2} :=
    isClosed_le continuous_const (by fun_prop)
  refine continuousOn_univ.1 ((ContinuousOn.union_of_isClosed ?_ ?_ h1 h2).mono fun p _ ↦
    le_total (c.dist p.2) (c.size / 2))
  · refine ContinuousOn.congr ?_ fun p hp ↦ c.pushIn_of_le p.1 hp
    refine c.continuousOn_param.comp (ContinuousOn.prodMk ?_ ?_) fun p hp ↦ c.pushIn_bounds p.1 hp
    · exact (by fun_prop : Continuous _).continuousOn
    · exact c.continuousOn_proj.comp continuous_snd.continuousOn fun p hp ↦
        lt_of_le_of_lt (show c.dist p.2 ≤ _ from hp) (half_lt_self c.size_pos)
  · exact continuous_snd.continuousOn.congr fun p hp ↦ c.pushIn_of_ge p.1 hp

theorem pushIn_zero (x : W) : c.pushIn (0, x) = x := by
  rcases le_total (c.dist x) (c.size / 2) with h | h
  · rw [c.pushIn_of_le 0 h, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul,
      max_eq_left (c.dist_nonneg x)]
    exact c.param_dist x (h.trans_lt (half_lt_self c.size_pos))
  · exact c.pushIn_of_ge 0 h

variable {X : Type} [TopologicalSpace X] {e : X → W}

section Interior

variable (he : IsOpenEmbedding e) (hr : range e = {x | 0 < c.dist x})

omit [TopologicalSpace X] in
include hr in
theorem exists_param_eq {t : ℝ} (y : S) (h₀ : 0 < t) (h₁ : t < c.size) :
    ∃ x, e x = c.param (t, y) := by
  have h : c.param (t, y) ∈ range e := hr ▸ h₀.trans_eq (c.dist_param t y h₀.le h₁).symm
  exact h

/-- **The open collar of the interior** `{f > 0}`. -/
def interior [CompactSpace W] [Nonempty X] : OpenCollar X S where
  dist x := c.dist (e x)
  proj x := c.proj (e x)
  size := c.size
  param q := invFun e (c.param q)
  continuous_dist := c.continuous_dist.comp he.continuous
  dist_pos x := (hr ▸ mem_range_self x : e x ∈ {x | 0 < c.dist x})
  size_pos := c.size_pos
  continuousOn_proj := c.continuousOn_proj.comp he.continuous.continuousOn fun _ hx ↦ hx
  continuousOn_param := by
    refine he.isEmbedding.continuousOn_iff.2 ?_
    have h1 : ContinuousOn c.param {q | 0 < q.1 ∧ q.1 < c.size} :=
      c.continuousOn_param.mono fun q hq ↦ ⟨hq.1.le, hq.2⟩
    refine h1.congr fun q hq ↦ ?_
    exact invFun_eq (c.exists_param_eq hr q.2 hq.1 hq.2)
  dist_param t y h₀ h₁ := by
    rw [invFun_eq (c.exists_param_eq hr y h₀ h₁), c.dist_param t y h₀.le h₁]
  proj_param t y h₀ h₁ := by
    rw [invFun_eq (c.exists_param_eq hr y h₀ h₁), c.proj_param t y h₀.le h₁]
  param_dist x hx := by
    rw [c.param_dist (e x) hx]
    exact leftInverse_invFun he.injective x
  isCompact δ hδ := by
    refine he.isEmbedding.isCompact_iff.2 ?_
    have h1 : e '' {x | δ ≤ c.dist (e x)} = {w | δ ≤ c.dist w} := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hw
        obtain ⟨x, rfl⟩ : w ∈ range e := hr ▸ hδ.trans_le hw
        exact ⟨x, hw, rfl⟩
    rw [h1]
    exact (isClosed_le continuous_const c.continuous_dist).isCompact

theorem apply_param_interior [CompactSpace W] [Nonempty X] {t : ℝ} (y : S) (h₀ : 0 < t)
    (h₁ : t < c.size) : e ((c.interior he hr).param (t, y)) = c.param (t, y) :=
  invFun_eq (c.exists_param_eq hr y h₀ h₁)

omit [TopologicalSpace X] in
include hr in
theorem exists_pushIn_eq (x : W) : ∃ z, e z = c.pushIn (1, x) := by
  have h : c.pushIn (1, x) ∈ range e := by
    refine hr ▸ show 0 < c.dist _ from ?_
    rw [c.dist_pushIn]
    exact lt_max_of_lt_right (by simpa using half_pos c.size_pos)
  exact h

/-- **The map** `W → X = W ∖ S` that pushes the boundary to the slice `{f = ε / 2}`. -/
def squeeze [Nonempty X] : C(W, X) where
  toFun x := invFun e (c.pushIn (1, x))
  continuous_toFun := by
    refine he.isEmbedding.continuous_iff.2 ?_
    exact (c.continuous_pushIn.comp (by fun_prop : Continuous fun x : W ↦
      ((1 : unitInterval), x))).congr fun x ↦ (invFun_eq (c.exists_pushIn_eq hr x)).symm

theorem apply_squeeze [Nonempty X] (x : W) : e (c.squeeze he hr x) = c.pushIn (1, x) :=
  invFun_eq (c.exists_pushIn_eq hr x)

theorem squeeze_incl [CompactSpace W] [Nonempty X] (y : S) :
    c.squeeze he hr (c.incl y) = (c.interior he hr).slice y := by
  have h0 : c.dist (c.incl y) = 0 := c.dist_param 0 y le_rfl c.size_pos
  have h1 : c.proj (c.incl y) = y := c.proj_param 0 y le_rfl c.size_pos
  have h2 := half_pos c.size_pos
  refine he.injective ((c.apply_squeeze he hr _).trans ?_)
  refine Eq.trans ?_ (c.apply_param_interior he hr y h2 (half_lt_self c.size_pos)).symm
  rw [c.pushIn_of_le 1 (h0.trans_le h2.le), h0, h1]
  simp [h2.le]

theorem mapsTo_squeeze [CompactSpace W] [Nonempty X] :
    MapsTo (c.squeeze he hr) c.boundary (c.interior he hr).collarSet := fun x hx ↦ by
  change c.dist (e _) < c.size
  rw [c.apply_squeeze he hr, c.dist_pushIn, show c.dist x = 0 from hx]
  exact max_lt c.size_pos (by simpa using half_lt_self c.size_pos)

theorem mapsTo_id_collar : MapsTo (ContinuousMap.id W) c.boundary {x | c.dist x < c.size} :=
  fun _ hx ↦ (show c.dist _ = 0 from hx).trans_lt c.size_pos

/-- The boundary is a deformation retract of the collar. -/
theorem bijective_pairPull_boundary {k : Type} [Field k] (n : ℕ) :
    Bijective (pairPull (k := k) (ContinuousMap.id W) c.mapsTo_id_collar n) := by
  let A : Set W := {x | c.dist x < c.size}
  have hb : ∀ (t : unitInterval) (x : A), 0 ≤ (t : ℝ) * c.dist x ∧ (t : ℝ) * c.dist x < c.size :=
    fun t x ↦ ⟨mul_nonneg t.2.1 (c.dist_nonneg x),
      (mul_le_of_le_one_left (c.dist_nonneg x) t.2.2).trans_lt x.2⟩
  let f : C(c.boundary, A) := ⟨fun x ↦ ⟨x, c.mapsTo_id_collar x.2⟩, by fun_prop⟩
  let p : C(A, S) := ⟨fun x ↦ c.proj x, c.continuousOn_proj.domRestrict⟩
  let g : C(A, c.boundary) :=
    ⟨fun x ↦ ⟨c.incl (p x), c.dist_param 0 _ le_rfl c.size_pos⟩, by fun_prop⟩
  have h1 : g.comp f = .id _ := ContinuousMap.ext fun x ↦ Subtype.ext <| by
    have h := c.param_dist x (c.mapsTo_id_collar x.2)
    rw [show c.dist x = 0 from x.2] at h
    exact h
  let H : (f.comp g).Homotopy (.id A) :=
    { toFun := fun q ↦ ⟨c.param ((q.1 : ℝ) * c.dist q.2, p q.2),
        (c.dist_param _ _ (hb _ _).1 (hb _ _).2).trans_lt (hb _ _).2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (c.continuousOn_param.comp_continuous ?_ fun q ↦ hb _ _) _
        have := c.continuous_dist
        exact (by fun_prop : Continuous _).prodMk (p.continuous.comp continuous_snd)
      map_zero_left := fun x ↦ Subtype.ext (by simp [f, g, incl])
      map_one_left := fun x ↦ Subtype.ext
        ((congrArg (fun t ↦ c.param (t, c.proj x)) (one_mul _)).trans (c.param_dist x x.2)) }
  let E : ContinuousMap.HomotopyEquiv c.boundary A := ⟨f, g, h1 ▸ .refl _, ⟨H⟩⟩
  refine (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).1
    (TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun i ↦ ?_) (fun i ↦ ?_) n)
  · rw [TopPair.ofSubsetMap_fst]
    exact (ContinuousMap.HomotopyEquiv.refl W).isIso_singularCohomologyMap _ k _ i
  · have hs : TopPair.Hom.snd (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.id W))
        c.mapsTo_id_collar) = TopCat.ofHom f :=
      TopCat.ext fun x ↦ Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ _)
    rw [hs]
    exact E.isIso_singularCohomologyMap _ k _ i

/-- **The pair** `(W, S)` has the cohomology of `(X, {f < ε})`, `X = W ∖ S`. -/
theorem bijective_pairPull_squeeze [CompactSpace W] [Nonempty X] {k : Type} [Field k] (n : ℕ) :
    Bijective (pairPull (k := k) (c.squeeze he hr) (c.mapsTo_squeeze he hr) n) := by
  have hA : IsOpen {x | c.dist x < c.size} := isOpen_lt c.continuous_dist continuous_const
  have h1 := bijective_pairPull_of_union (k := k) (e := ⟨e, he.continuous⟩) he hA
    (fun z ↦ (lt_or_ge 0 (c.dist z)).imp (fun h ↦ hr ▸ h) fun h ↦ h.trans_lt c.size_pos)
    (A := (c.interior he hr).collarSet) (fun x ↦ .rfl) n
  have h4 : ∀ (t : unitInterval) (x : W), x ∈ c.boundary → c.dist (c.pushIn (t, x)) < c.size := by
    intro t x hx
    rw [c.dist_pushIn, show c.dist x = 0 from hx]
    exact max_lt c.size_pos ((mul_le_of_le_one_left (half_pos c.size_pos).le t.2.2).trans_lt
      (half_lt_self c.size_pos))
  let g : C(W, W) := (⟨e, he.continuous⟩ : C(X, W)).comp (c.squeeze he hr)
  have hg : ∀ x, g x = c.pushIn (1, x) := c.apply_squeeze he hr
  have hgm : MapsTo g c.boundary {x | c.dist x < c.size} := fun x hx ↦
    (congrArg c.dist (hg x)).trans_lt (h4 1 x hx)
  let H : (ContinuousMap.id W).Homotopy g :=
    { toFun := c.pushIn
      continuous_toFun := c.continuous_pushIn
      map_zero_left := c.pushIn_zero
      map_one_left := fun x ↦ (hg x).symm }
  have h5 : pairPull (k := k) (ContinuousMap.id W) c.mapsTo_id_collar n = pairPull g hgm n :=
    pairPull_eq_of_homotopy c.mapsTo_id_collar hgm H h4 n
  exact bijective_pairPull_of_comp (k := k) (c.mapsTo_squeeze he hr) (g := ⟨e, he.continuous⟩)
    (C := {x | c.dist x < c.size}) (fun x hx ↦ hx) n h1 (h5 ▸ c.bijective_pairPull_boundary n)

end Interior

end ClosedCollar

end TopComb
