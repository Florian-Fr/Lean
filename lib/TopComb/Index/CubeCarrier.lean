module

public import TopComb.Polytope.Cube
public import TopComb.Index.Connectivity
public import TopComb.Homotopy.Sphere
public import TopComb.MW.LinearFrame.Extension

@[expose] public section

/-!
# Equivariant maps from cube skeleta with prescribed carriers

Let `τ` be a continuous involution of `Y` and assign to every face `F` of the cube `[-1, 1]ⁿ`
(`TopComb.Polytope.CubeFace`) a set `C F ⊆ Y`, monotone in `F`, with `τ (C F) ⊆ C (-F)`, and
`(dim F - 1)`-connected for the faces of dimension at most `t < n`. Then there is a continuous map
`f` from the `t`-skeleton of the cube to `Y` with `f (-x) = τ (f x)` that sends every face `F` into
`C F` (`exists_equivariant_map_cubeSkeleton`). With the connectivity of the skeleton (Lemma 18 of
arXiv:2604.01510), `τ` has coindex at least `t` (`coindexGE_of_cubeCarrier`). It gives
Theorem 17 of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski) and, by an argument
different from the paper's, Lemma 5. It is the cubical analogue of
`TopComb.ConnectedCover.coindex`.

The map is built on the sets `cubeLowSet n m` of points of the cube with fewer than `m` free
coordinates, by induction on `m` (`IsCubeCarrierMapOn.extend`). A face `F` of dimension `m` is
the image of the cube of `Fin m → ℝ` under `F.param`, whose boundary sphere goes into
`cubeLowSet n m`. Since `C F` is `(m - 1)`-connected, the map on the boundary extends over the
face (`TopComb.exists_extension_closedBall_of_connGE`). The faces of dimension `m` come in pairs
`{F, -F}`; the extension is chosen on the face `F` whose first fixed coordinate is `+1`
(`CubeFace.IsPos`) and transported to `-F` by `τ`.
-/

noncomputable section

open Set Metric

namespace TopComb

/-! ### Extension over the cube of a connected target -/

/-- **Extension into an `(m - 1)`-connected set.** A continuous map from the boundary sphere of the
cube of `Fin m → ℝ` (sup norm) into an `(m - 1)`-connected set `T` extends over the cube with
values in `T`. -/
theorem exists_extension_closedBall_of_connGE {m : ℕ} {Y : Type*} [TopologicalSpace Y]
    {T : Set Y} (hT : ConnGE T ((m : ℤ) - 1)) (g : (Fin m → ℝ) → Y)
    (hg : ContinuousOn g (sphere 0 1)) (hgT : MapsTo g (sphere 0 1) T) :
    ∃ G : (Fin m → ℝ) → Y, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) T ∧
      EqOn G g (sphere 0 1) := by
  rcases m with _ | d
  · obtain ⟨y, hy⟩ := (connGE_neg_one_iff.1 (by simpa using hT)).some
    refine ⟨fun _ => y, continuousOn_const, fun _ _ => hy, fun x hx => ?_⟩
    have : ‖x‖ = 0 := by simp [Subsingleton.elim x 0]
    rw [mem_sphere_zero_iff_norm, this] at hx
    exact absurd hx zero_ne_one
  · refine MW.LinearFrame.exists_extension_of_nullhomotopic g hg hgT ?_
    have hc : ConnectedCover.ConnectedBelow T (d + 1) :=
      ConnGE.connectedBelow (by simpa using hT) (Nat.le_add_left 1 d)
    let u := unitSphereHomeomorph (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
    let ρ : C(sphere (0 : Fin (d + 1) → ℝ) 1, T) := ⟨hgT.restrict g _ _, hg.mapsToRestrict hgT⟩
    have h1 : (ρ.comp ⟨u.symm, u.symm.continuous⟩).Nullhomotopic :=
      ConnectedCover.null hc (Nat.lt_succ_self d) _
    have h2 := h1.comp_left ⟨u, u.continuous⟩
    have hρ : (ρ.comp ⟨u.symm, u.symm.continuous⟩).comp ⟨u, u.continuous⟩ = ρ := by
      ext x
      simp
    rw [hρ] at h2
    exact h2

namespace Polytope

/-! ### Faces of the cube: orientation and boundaries -/

namespace CubeFace

variable {n : ℕ}

/-- The first fixed coordinate of the face is `+1`. Of two antipodal faces of dimension below `n`,
exactly one has this property (`isPos_neg_iff`). -/
def IsPos (F : CubeFace n) : Prop := ∃ j, F j = 1 ∧ ∀ i < j, F i = 0

theorem isPos_iff_of_min {F : CubeFace n} {j₀ : Fin n} (h0 : F j₀ ≠ 0)
    (hmin : ∀ i < j₀, F i = 0) : F.IsPos ↔ F j₀ = 1 := by
  constructor
  · rintro ⟨j, hj, hjmin⟩
    rcases lt_trichotomy j j₀ with h | rfl | h
    · rw [hmin j h] at hj
      exact absurd hj (by decide)
    · exact hj
    · exact absurd (hjmin j₀ h) h0
  · exact fun h => ⟨j₀, h, hmin⟩

theorem isPos_neg_iff {F : CubeFace n} (h : ∃ j, F j ≠ 0) : (-F).IsPos ↔ ¬ F.IsPos := by
  classical
  let s := Finset.univ.filter fun j => F j ≠ 0
  have hs : s.Nonempty := let ⟨j, hj⟩ := h; ⟨j, by simp [s, hj]⟩
  have h0 : F (s.min' hs) ≠ 0 := (Finset.mem_filter.1 (s.min'_mem hs)).2
  have hmin : ∀ i < s.min' hs, F i = 0 := fun i hi => by
    by_contra hne
    exact absurd (s.min'_le i (by simp [s, hne])) (not_le.2 hi)
  rw [isPos_iff_of_min h0 hmin, isPos_iff_of_min (neg_apply_ne_zero.2 h0)
    (fun i hi => by rw [neg_apply, hmin i hi, neg_zero]), neg_apply]
  revert h0
  generalize F (s.min' hs) = a
  cases a <;> decide

theorem exists_ne_zero_of_dim_lt {F : CubeFace n} (h : F.dim < n) : ∃ j, F j ≠ 0 := by
  by_contra h'
  simp only [not_exists, not_not] at h'
  have : F.free = Finset.univ := Finset.eq_univ_of_forall fun j => mem_free.2 (h' j)
  rw [dim, this, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

/-- Every face of dimension at most `t ≤ n` lies in a face of dimension `t`. -/
theorem exists_le_dim_eq {t : ℕ} (G : CubeFace n) (hG : G.dim ≤ t) (ht : t ≤ n) :
    ∃ F : CubeFace n, G ≤ F ∧ F.dim = t := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, t = G.dim + d := ⟨t - G.dim, by omega⟩
  induction d generalizing G with
  | zero => exact ⟨G, le_rfl, by omega⟩
  | succ d ih =>
    obtain ⟨j, hj⟩ := exists_ne_zero_of_dim_lt (F := G) (by omega)
    let G' : CubeFace n := fun i => if i = j then 0 else G i
    have hle : G ≤ G' := fun i hi => by
      have hij : i ≠ j := fun h => hi (by simp [G', h])
      simp [G', hij]
    have hfree : G'.free = insert j G.free := by
      ext i
      rw [mem_free, Finset.mem_insert, mem_free]
      by_cases hij : i = j
      · simp [G', hij]
      · simp [G', hij]
    have hdim : G'.dim = G.dim + 1 := by
      rw [dim, hfree, Finset.card_insert_of_notMem (fun h => hj (mem_free.1 h)), dim]
    obtain ⟨F, hF, hFd⟩ := ih G' (by omega) (by omega)
    exact ⟨F, hle.trans hF, hFd⟩

theorem eq_of_le_of_dim_eq {F G : CubeFace n} (h : F ≤ G) (hd : F.dim = G.dim) : F = G := by
  have hfree : F.free = G.free :=
    Finset.eq_of_subset_of_card_le (free_mono h) (by rw [← dim, ← dim, hd])
  funext j
  by_cases hG : G j = 0
  · have : j ∈ F.free := hfree ▸ mem_free.2 hG
    rw [mem_free.1 this, hG]
  · exact h j hG

theorem param_apply_freeEquiv (F : CubeFace n) (y : Fin F.dim → ℝ) (i : Fin F.dim) :
    F.param y (F.freeEquiv i) = y i := by
  have := congrFun (coord_param F y) i
  rwa [coord_apply] at this

/-- The parametrization sends the boundary sphere to points with fewer free coordinates. -/
theorem dim_ofPoint_param_lt {F : CubeFace n} {y : Fin F.dim → ℝ}
    (hy : y ∈ sphere (0 : Fin F.dim → ℝ) 1) : (ofPoint (F.param y)).dim < F.dim := by
  have hx := param_mem_toSet (sphere_subset_closedBall hy)
  have hle := (ofPoint_le_iff hx.1).2 hx
  obtain ⟨i, hi⟩ : ∃ i, ¬ |y i| < 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := (pi_norm_lt_iff zero_lt_one).2 fun i => by rw [Real.norm_eq_abs]; exact h i
    rw [mem_sphere_zero_iff_norm.1 hy] at this
    exact lt_irrefl _ this
  refine lt_of_le_of_ne (dim_mono hle) fun heq => hi ?_
  have hF := eq_of_le_of_dim_eq hle heq
  have hz : ofPoint (F.param y) (F.freeEquiv i) = 0 := by
    rw [hF]
    exact mem_free.1 (F.freeEquiv i).2
  rw [ofPoint_eq_zero_iff, param_apply_freeEquiv] at hz
  exact hz

/-- A point of a face with fewer free coordinates than the face lies on its boundary sphere. -/
theorem coord_mem_sphere {F : CubeFace n} {x : Fin n → ℝ} (hx : x ∈ F.toSet)
    (hlow : (ofPoint x).dim < F.dim) : F.coord x ∈ sphere (0 : Fin F.dim → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm (mem_closedBall_zero_iff.1 (mem_closedBall_coord hx.1)) ?_
  have hsub := free_mono ((ofPoint_le_iff hx.1).2 hx)
  obtain ⟨j, hjF, hjn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
    ⟨hsub, fun h => by rw [dim, dim, h] at hlow; exact lt_irrefl _ hlow⟩)
  have h1 : |x j| = 1 := le_antisymm (mem_cube.1 hx.1 j)
    (not_lt.1 fun h => hjn (mem_free.2 (ofPoint_eq_zero_iff.2 h)))
  have := norm_le_pi_norm (F.coord x) (F.freeEquiv.symm ⟨j, hjF⟩)
  rwa [coord_apply, Equiv.apply_symm_apply, Real.norm_eq_abs, h1] at this

/-- A point of a face with as many free coordinates as the face has it as its smallest face. -/
theorem ofPoint_eq_of_not_lt {F : CubeFace n} {x : Fin n → ℝ} (hx : x ∈ F.toSet)
    (h : ¬ (ofPoint x).dim < F.dim) : ofPoint x = F :=
  have hle := (ofPoint_le_iff hx.1).2 hx
  eq_of_le_of_dim_eq hle (le_antisymm (dim_mono hle) (not_lt.1 h))

end CubeFace

open CubeFace

/-! ### The induction -/

/-- The points of the cube with fewer than `m` free coordinates: the union of the faces of
dimension below `m`. -/
def cubeLowSet (n m : ℕ) : Set (Fin n → ℝ) := {x | x ∈ cube n ∧ (ofPoint x).dim < m}

theorem neg_mem_cubeLowSet {n m : ℕ} {x : Fin n → ℝ} (hx : x ∈ cubeLowSet n m) :
    -x ∈ cubeLowSet n m :=
  ⟨neg_mem_cube hx.1, by rw [ofPoint_neg, dim_neg]; exact hx.2⟩

theorem cubeLowSet_succ_eq (n m : ℕ) :
    cubeLowSet n (m + 1) = ⋃ F : {F : CubeFace n // F.dim ≤ m}, F.1.toSet := by
  ext x
  simp only [mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨hx, hm⟩
    exact ⟨ofPoint x, by omega, mem_toSet_ofPoint hx⟩
  · rintro ⟨F, hF, hx⟩
    exact ⟨hx.1, by have := dim_mono ((ofPoint_le_iff hx.1).2 hx); omega⟩

theorem cubeLowSet_succ_eq_skeleton (n t : ℕ) : cubeLowSet n (t + 1) = skeleton (cube n) t := by
  ext x
  rw [mem_skeleton_cube, ← dim_ofPoint]
  exact and_congr_right fun _ => Nat.lt_succ_iff

variable {Y : Type*} [TopologicalSpace Y] {τ : Y → Y} {n : ℕ} {C : CubeFace n → Set Y}

/-- `f` is continuous and equivariant on `cubeLowSet n m` and sends each face into its carrier. -/
structure IsCubeCarrierMapOn (τ : Y → Y) (C : CubeFace n → Set Y) (m : ℕ)
    (f : (Fin n → ℝ) → Y) : Prop where
  cont : ContinuousOn f (cubeLowSet n m)
  equivariant : ∀ x ∈ cubeLowSet n m, f (-x) = τ (f x)
  carrier : ∀ x ∈ cubeLowSet n m, ∀ F : CubeFace n, x ∈ F.toSet → f x ∈ C F

/-- **The induction step**: a carrier map on the faces of dimension below `m < n` extends to the
faces of dimension `m`, if the carriers of those faces are `(m - 1)`-connected. -/
theorem IsCubeCarrierMapOn.extend (hτ : Continuous τ) (hinv : Function.Involutive τ)
    (hmono : ∀ F G, F ≤ G → C F ⊆ C G) (hsym : ∀ F, τ '' C F ⊆ C (-F)) {m : ℕ} (hm : m < n)
    (hconn : ∀ F : CubeFace n, F.dim = m → ConnGE (C F) ((m : ℤ) - 1))
    {f : (Fin n → ℝ) → Y} (hf : IsCubeCarrierMapOn τ C m f) :
    ∃ f' : (Fin n → ℝ) → Y, IsCubeCarrierMapOn τ C (m + 1) f' := by
  classical
  -- extensions over the faces of dimension `m`
  have hext : ∀ F : CubeFace n, F.dim = m → ∃ G : (Fin F.dim → ℝ) → Y,
      ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) (C F) ∧
        EqOn G (f ∘ F.param) (sphere 0 1) := by
    intro F hF
    have hlow : ∀ y ∈ sphere (0 : Fin F.dim → ℝ) 1, F.param y ∈ cubeLowSet n m := fun y hy =>
      ⟨(param_mem_toSet (sphere_subset_closedBall hy)).1, hF ▸ dim_ofPoint_param_lt hy⟩
    refine exists_extension_closedBall_of_connGE (by rw [hF]; exact hconn F hF) _
      (hf.cont.comp F.continuous_param.continuousOn hlow) fun y hy => ?_
    exact hf.carrier _ (hlow y hy) F (param_mem_toSet (sphere_subset_closedBall hy))
  choose G hGc hGm hGe using hext
  let h : CubeFace n → (Fin n → ℝ) → Y := fun F x =>
    if hF : F.dim = m then G F hF (F.coord x) else f x
  have h_eq : ∀ F (hF : F.dim = m) x, h F x = G F hF (F.coord x) := fun F hF x => by
    simp only [h, hF, dite_true]
  -- on the boundary of a face, `h` agrees with `f`
  have h_low : ∀ F, F.dim = m → ∀ x ∈ F.toSet, x ∈ cubeLowSet n m → h F x = f x := by
    intro F hF x hx hlow
    rw [h_eq F hF, hGe F hF (coord_mem_sphere hx (hF ▸ hlow.2)), Function.comp_apply,
      param_coord hx]
  have h_cont : ∀ F, F.dim = m → ContinuousOn (h F) F.toSet := by
    intro F hF
    refine ((hGc F hF).comp F.coord.continuous.continuousOn
      fun x (hx : x ∈ F.toSet) => mem_closedBall_coord hx.1).congr fun x _ => h_eq F hF x
  have h_maps : ∀ F, F.dim = m → ∀ x ∈ F.toSet, h F x ∈ C F := fun F hF x hx => by
    rw [h_eq F hF]
    exact hGm F hF (mem_closedBall_coord hx.1)
  let f' : (Fin n → ℝ) → Y := fun x =>
    if (ofPoint x).dim < m then f x
    else if (ofPoint x).IsPos then h (ofPoint x) x else τ (h (ofPoint (-x)) (-x))
  have f'_low : ∀ x ∈ cubeLowSet n m, f' x = f x := fun x hx => by simp only [f', hx.2, ↓reduceIte]
  have f'_new : ∀ x, ¬ (ofPoint x).dim < m → f' x =
      if (ofPoint x).IsPos then h (ofPoint x) x else τ (h (ofPoint (-x)) (-x)) :=
    fun x hx => by simp only [f', hx, ↓reduceIte]
  -- the new points
  have hnew : ∀ x ∈ cubeLowSet n (m + 1), x ∉ cubeLowSet n m → (ofPoint x).dim = m := by
    intro x hx hx'
    have : ¬ (ofPoint x).dim < m := fun h => hx' ⟨hx.1, h⟩
    have := hx.2
    omega
  have hpair : ∀ F : CubeFace n, F.dim = m → ((-F).IsPos ↔ ¬ F.IsPos) := fun F hF =>
    isPos_neg_iff (exists_ne_zero_of_dim_lt (hF ▸ hm))
  -- `f'` on a face of dimension `m`
  have f'_pos : ∀ F, F.dim = m → F.IsPos → EqOn f' (h F) F.toSet := by
    intro F hF hpos x hx
    by_cases hlow : (ofPoint x).dim < m
    · rw [f'_low x ⟨hx.1, hlow⟩, h_low F hF x hx ⟨hx.1, hlow⟩]
    · have hofp := ofPoint_eq_of_not_lt hx (hF ▸ hlow)
      rw [f'_new x hlow, hofp]
      simp only [hpos, ↓reduceIte]
  have f'_neg : ∀ F, F.dim = m → ¬ F.IsPos → EqOn f' (fun x => τ (h (-F) (-x))) F.toSet := by
    intro F hF hpos x hx
    have hx' : -x ∈ (-F).toSet := neg_mem_toSet_neg hx
    by_cases hlow : (ofPoint x).dim < m
    · have hl : x ∈ cubeLowSet n m := ⟨hx.1, hlow⟩
      simp only
      rw [f'_low x hl, h_low (-F) (by rw [dim_neg, hF]) (-x) hx' (neg_mem_cubeLowSet hl),
        hf.equivariant x hl, hinv]
    · have hofp := ofPoint_eq_of_not_lt hx (hF ▸ hlow)
      rw [f'_new x hlow, ofPoint_neg, hofp]
      simp only [hpos, ↓reduceIte]
  refine ⟨f', ⟨?_, ?_, ?_⟩⟩
  · -- continuity, piece by piece
    rw [cubeLowSet_succ_eq]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun F => F.1.isClosed_toSet)
      fun ⟨F, hFm⟩ => ?_
    rcases lt_or_eq_of_le hFm with hlt | hF
    · refine (hf.cont.mono fun x (hx : x ∈ F.toSet) => ⟨hx.1, ?_⟩).congr
        fun x (hx : x ∈ F.toSet) => f'_low x ⟨hx.1, ?_⟩
      · exact lt_of_le_of_lt (dim_mono ((ofPoint_le_iff hx.1).2 hx)) hlt
      · exact lt_of_le_of_lt (dim_mono ((ofPoint_le_iff hx.1).2 hx)) hlt
    · by_cases hpos : F.IsPos
      · exact (h_cont F hF).congr (f'_pos F hF hpos)
      · refine (hτ.comp_continuousOn ((h_cont (-F) (by rw [dim_neg, hF])).comp
          continuous_neg.continuousOn fun x hx => neg_mem_toSet_neg hx)).congr
          (f'_neg F hF hpos)
  · -- equivariance
    intro x hx
    by_cases hlow : x ∈ cubeLowSet n m
    · rw [f'_low x hlow, f'_low (-x) (neg_mem_cubeLowSet hlow), hf.equivariant x hlow]
    · set F := ofPoint x with hFdef
      have hF := hnew x hx hlow
      have hxF : x ∈ F.toSet := mem_toSet_ofPoint hx.1
      have hxF' : -x ∈ (-F).toSet := neg_mem_toSet_neg hxF
      by_cases hpos : F.IsPos
      · rw [f'_pos F hF hpos hxF, f'_neg (-F) (by rw [dim_neg, hF])
          (by rw [hpair F hF]; exact not_not.2 hpos) hxF']
        simp only [neg_neg]
      · rw [f'_neg F hF hpos hxF, f'_pos (-F) (by rw [dim_neg, hF]) ((hpair F hF).2 hpos) hxF',
          hinv]
  · -- carriers
    intro x hx F' hxF'
    by_cases hlow : x ∈ cubeLowSet n m
    · rw [f'_low x hlow]
      exact hf.carrier x hlow F' hxF'
    · set F := ofPoint x with hFdef
      have hF := hnew x hx hlow
      have hxF : x ∈ F.toSet := mem_toSet_ofPoint hx.1
      refine hmono F F' ((ofPoint_le_iff hx.1).2 hxF') ?_
      by_cases hpos : F.IsPos
      · rw [f'_pos F hF hpos hxF]
        exact h_maps F hF x hxF
      · rw [f'_neg F hF hpos hxF]
        have := hsym (-F) ⟨_, h_maps (-F) (by rw [dim_neg, hF]) (-x) (neg_mem_toSet_neg hxF), rfl⟩
        rwa [neg_neg] at this

/-- **Equivariant carrier extension over the cube skeleton.** Let `τ` be a continuous involution
of `Y`, `t < n`, and `C` an assignment of subsets of `Y` to the faces of the cube `[-1, 1]ⁿ`,
monotone, with `τ (C F) ⊆ C (-F)`, and with `C F` `(dim F - 1)`-connected for every face of
dimension at most `t`. Then there is a continuous map `f` from the `t`-skeleton of the cube to `Y`
with `f (-x) = τ (f x)` and `f x ∈ C F` whenever `x ∈ F`. -/
theorem exists_equivariant_map_cubeSkeleton (hτ : Continuous τ) (hinv : Function.Involutive τ)
    {t : ℕ} (ht : t < n) (C : CubeFace n → Set Y) (hmono : ∀ F G, F ≤ G → C F ⊆ C G)
    (hsym : ∀ F, τ '' C F ⊆ C (-F))
    (hconn : ∀ F : CubeFace n, F.dim ≤ t → ConnGE (C F) ((F.dim : ℤ) - 1)) :
    ∃ f : C(skeleton (cube n) t, Y), (∀ x, f (skeletonNeg n t x) = τ (f x)) ∧
      ∀ (F : CubeFace n) (x : skeleton (cube n) t), x.1 ∈ F.toSet → f x ∈ C F := by
  -- a point of `Y`, from the carrier of a vertex
  let v : CubeFace n := fun _ => 1
  have hv : v.dim = 0 := by simp [v, dim, free]
  obtain ⟨y₀, -⟩ : (C v).Nonempty := by
    have h := hconn v (by omega)
    rw [hv] at h
    exact nonempty_subtype.1 (connGE_neg_one_iff.1 (by simpa using h))
  have key : ∀ m ≤ t + 1, ∃ f : (Fin n → ℝ) → Y, IsCubeCarrierMapOn τ C m f := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => y₀, ⟨fun x hx => absurd hx.2 (Nat.not_lt_zero _), fun x hx => absurd hx.2
        (Nat.not_lt_zero _), fun x hx => absurd hx.2 (Nat.not_lt_zero _)⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, hf⟩ := ih (by omega)
      exact hf.extend hτ hinv hmono hsym (by omega) (fun F hF => hF ▸ hconn F (by omega))
  obtain ⟨f, hf⟩ := key (t + 1) le_rfl
  have hS := cubeLowSet_succ_eq_skeleton n t
  have hc : ContinuousOn f (skeleton (cube n) t) := hS ▸ hf.cont
  have hmem : ∀ x : skeleton (cube n) t, x.1 ∈ cubeLowSet n (t + 1) := fun x => by
    rw [hS]
    exact x.2
  refine ⟨⟨fun x => f x.1, hc.domRestrict⟩, fun x => ?_, fun F x hx => ?_⟩
  · exact hf.equivariant x.1 (hmem x)
  · exact hf.carrier x.1 (hmem x) F hx

/-- **Coindex from carriers.** Under the hypotheses of `exists_equivariant_map_cubeSkeleton`, the
involution `τ` has coindex at least `t`: the `t`-skeleton of the cube is `(t - 1)`-connected
(Lemma 18 of arXiv:2604.01510), so it receives an equivariant map from the `t`-sphere. -/
theorem coindexGE_of_cubeCarrier (hτ : Continuous τ) (hinv : Function.Involutive τ)
    {t : ℕ} (ht : t < n) (C : CubeFace n → Set Y) (hmono : ∀ F G, F ≤ G → C F ⊆ C G)
    (hsym : ∀ F, τ '' C F ⊆ C (-F))
    (hconn : ∀ F : CubeFace n, F.dim ≤ t → ConnGE (C F) ((F.dim : ℤ) - 1)) :
    CoindexGE τ t := by
  obtain ⟨f, hf, -⟩ := exists_equivariant_map_cubeSkeleton hτ hinv ht C hmono hsym hconn
  have hskel : CoindexGE (skeletonNeg n t) t := by
    rcases t with _ | k
    · have hv : (fun _ => (1 : ℝ)) ∈ skeleton (cube n) 0 :=
        mem_skeleton_cube.2 ⟨mem_cube.2 fun _ => by simp, by simp⟩
      exact ConnectedCover.coindex_zero (skeletonNeg_involutive n 0) ⟨_, hv⟩
    · exact ConnectedCover.coindex (skeletonNeg_involutive n (k + 1))
        (ConnGE.connectedBelow (by simpa using connGE_skeleton_cube n (k + 1)) (by omega))
  obtain ⟨g, hg⟩ := hskel
  exact ⟨f.comp g, fun x => by simp only [ContinuousMap.comp_apply, hg x, hf]⟩

end Polytope

end TopComb
