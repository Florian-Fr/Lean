module

public import TopComb.HomPlus.TorusFront
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Grid paths and torus fronts

* `GridPath m n`: directed paths on the integer grid with `m` northbound edges `(0, 1)` and `n`
  eastbound edges `(1, 0)` from `(-x, x)` to `(n - x, m + x)`, for some integer `x`.
* `Front m n`: **torus fronts**, the orbits of the group `ℤ × ℤ` on the grid paths. The generators
  act by the translations by `(-1, 1)` and `(n, m)`.
* `Front.northEquiv`: a torus front is given by the set of its northbound edges, a set of `m`
  residue classes modulo `m + n`.
* `Front.existsUnique_representative`: each front has a unique representative that starts from the
  origin.
* `GridPath.exists_flip`: the description of flips by sets of northbound edges agrees with the
  replacement of the corners `(a, b)` by `(a + 1, b - 1)`. If the vertex `0` is flipped, both end
  points are moved.
* `existsUnique_flip`: a flip is given by a front and a set of pairwise noninterfering sharp corners
  of this front, northwestern or southeastern.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.4.2,
  pp. 360–362.
-/

@[expose] public section

open Finset

namespace TopComb.TorusFront

variable {m n : ℕ}

/-! ### Grid paths -/

/-- **A grid path** with `m` northbound and `n` eastbound edges: a directed path on the integer grid
with steps `(0, 1)` and `(1, 0)` that connects the point `(-x, x)` with the point `(n - x, m + x)`,
for some integer `x`. It is given by its `m + n + 1` vertices. -/
@[ext]
structure GridPath (m n : ℕ) where
  /-- The vertices of the path. -/
  pt : Fin (m + n + 1) → ℤ × ℤ
  /-- The end points. -/
  ends : ∃ x : ℤ, pt 0 = (-x, x) ∧ pt (Fin.last _) = (n - x, m + x)
  /-- Each edge is northbound or eastbound. -/
  step : ∀ i : Fin (m + n), pt i.succ = pt i.castSucc + (0, 1) ∨ pt i.succ = pt i.castSucc + (1, 0)

namespace GridPath

variable {p q : GridPath m n} {b : ℤ → ℤ}

/-- The vertices of the grid path with a given height function `b`. -/
def heightPt (m n : ℕ) (b : ℤ → ℤ) (i : Fin (m + n + 1)) : ℤ × ℤ := (i.val - b i.val, b i.val)

/-- The set of the northbound edges of a grid path. The edge `i` leads from the vertex `i` to the
vertex `i + 1`. -/
def north (p : GridPath m n) : Finset (ZMod (m + n)) :=
  (univ.filter fun i : Fin (m + n) => p.pt i.succ = p.pt i.castSucc + (0, 1)).image
    fun i => ((i.val : ℕ) : ZMod (m + n))

theorem natCast_mem_north (i : Fin (m + n)) :
    ((i.val : ℕ) : ZMod (m + n)) ∈ p.north ↔ p.pt i.succ = p.pt i.castSucc + (0, 1) := by
  rw [north, mem_image]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h
    obtain rfl := Fin.ext h
    exact (mem_filter.1 hj).2
  · exact fun h => ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

/-- The vertices of a grid path in terms of a height function. -/
theorem pt_eq (h : IsHeight p.north b) (h₀ : b 0 = (p.pt 0).2) : p.pt = heightPt m n b := by
  funext i
  induction i using Fin.induction with
  | zero =>
    obtain ⟨x, hx, -⟩ := p.ends
    rw [hx] at h₀
    rw [hx, heightPt, Fin.val_zero, Nat.cast_zero, h₀, zero_sub]
  | succ i ih =>
    have h₁ := h i.val
    have h₂ := natCast_mem_north (p := p) i
    rw [heightPt, Fin.val_castSucc] at ih
    rw [heightPt, Fin.val_succ, Nat.cast_succ, h₁, Int.cast_natCast]
    split_ifs with h₃
    · rw [h₂.1 h₃, ih]
      ext <;> simp
    · rw [(p.step i).resolve_left (h₂.not.1 h₃), ih]
      ext <;> simp
      ring

/-- A grid path has `m` northbound edges. -/
theorem card_north [NeZero (m + n)] (p : GridPath m n) : #p.north = m := by
  obtain ⟨b, hb, h₀⟩ := exists_isHeight p.north
  obtain ⟨x, hx, hx'⟩ := p.ends
  have h₁ := hb.add_const x
  have h₂ := pt_eq h₁ (by simp only [h₀, hx, zero_add])
  have h₃ := h₁.add_period 0
  rw [h₂, heightPt, Fin.val_last] at hx'
  have h₄ := (Prod.ext_iff.1 hx').2
  simp only [zero_add, h₀] at h₃ h₄
  omega

variable [NeZero (m + n)]

/-- The grid path with a given height function. -/
def ofHeight {S : Finset (ZMod (m + n))} (hS : #S = m) (h : IsHeight S b) : GridPath m n where
  pt := heightPt m n b
  ends := ⟨b 0, by simp [heightPt], by
    have h₁ := h.add_period 0
    rw [zero_add, hS] at h₁
    rw [heightPt, Fin.val_last, h₁]
    ext <;> push_cast <;> ring⟩
  step i := by
    have h₁ := h i.val
    simp only [heightPt, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, h₁]
    split_ifs
    · exact Or.inl (by ext <;> simp)
    · exact Or.inr (by ext <;> simp; ring)

theorem north_ofHeight {S : Finset (ZMod (m + n))} (hS : #S = m) (h : IsHeight S b) :
    (ofHeight hS h).north = S := by
  ext z
  obtain ⟨i, rfl⟩ : ∃ i : Fin (m + n), ((i.val : ℕ) : ZMod (m + n)) = z :=
    ⟨⟨z.val, ZMod.val_lt z⟩, by simp⟩
  have h₁ := h.mem_iff i.val
  rw [Int.cast_natCast] at h₁
  rw [natCast_mem_north, h₁, ofHeight]
  simp only [heightPt, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, Prod.ext_iff]
  constructor
  · exact fun h => h.2
  · intro h
    simp only [h, Prod.fst_add, Prod.snd_add, add_zero, and_true]
    ring

omit [NeZero (m + n)] in
theorem exists_height (p : GridPath m n) : ∃ b, IsHeight p.north b ∧ p.pt = heightPt m n b := by
  obtain ⟨b, hb, h₀⟩ := exists_isHeight p.north
  have h₁ := hb.add_const (p.pt 0).2
  exact ⟨_, h₁, pt_eq h₁ (by simp only [h₀, zero_add])⟩

end GridPath

/-! ### Torus fronts -/

/-- The translation of a function with values in the plane by an element of the group `ℤ × ℤ`, whose
generators act by the translations by `(-1, 1)` and `(n, m)`. -/
def translate (m n : ℕ) {ι : Type*} (u : ℤ × ℤ) (p : ι → ℤ × ℤ) (i : ι) : ℤ × ℤ :=
  p i + (u.1 • (-1, 1) + u.2 • ((n : ℤ), (m : ℤ)))

theorem translate_add {ι : Type*} (u v : ℤ × ℤ) (p : ι → ℤ × ℤ) :
    translate m n (u + v) p = translate m n u (translate m n v p) := by
  funext i
  simp only [translate, Prod.fst_add, Prod.snd_add, add_smul]
  ac_rfl

theorem translate_zero {ι : Type*} (p : ι → ℤ × ℤ) : translate m n 0 p = p := by
  funext i
  simp [translate]

/-- Two grid paths are equivalent if they belong to the same orbit of the action of `ℤ × ℤ`. -/
instance gridPathSetoid (m n : ℕ) : Setoid (GridPath m n) where
  r p q := ∃ u : ℤ × ℤ, q.pt = translate m n u p.pt
  iseqv := {
    refl := fun p => ⟨0, (translate_zero _).symm⟩
    symm := by
      rintro p q ⟨u, hu⟩
      exact ⟨-u, by rw [hu, ← translate_add, neg_add_cancel, translate_zero]⟩
    trans := by
      rintro p q r ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨v + u, by rw [hv, hu, translate_add]⟩ }

theorem gridPath_equiv_iff {p q : GridPath m n} :
    p ≈ q ↔ ∃ u : ℤ × ℤ, q.pt = translate m n u p.pt := Iff.rfl

/-- **Torus fronts** are the orbits of the action of `ℤ × ℤ` on the set of grid paths. -/
def Front (m n : ℕ) : Type := Quotient (gridPathSetoid m n)

/-- The front of a grid path. -/
def GridPath.front (p : GridPath m n) : Front m n := Quotient.mk _ p

theorem GridPath.north_eq_of_equiv {p q : GridPath m n} (h : p ≈ q) : p.north = q.north := by
  obtain ⟨u, hu⟩ := h
  have h : ∀ i : Fin (m + n), p.pt i.succ = p.pt i.castSucc + (0, 1) ↔
      q.pt i.succ = q.pt i.castSucc + (0, 1) := fun i => by
    rw [hu, translate, translate, add_right_comm, add_left_inj]
  rw [north, north]
  simp only [h]

theorem GridPath.equiv_iff_north_eq {p q : GridPath m n} : p ≈ q ↔ p.north = q.north := by
  refine ⟨north_eq_of_equiv, fun h => ?_⟩
  obtain ⟨b, hb, hp⟩ := p.exists_height
  obtain ⟨c, hc, hq⟩ := q.exists_height
  have h₁ := hb.eq_add (h ▸ hc)
  refine ⟨(c 0 - b 0, 0), funext fun i => ?_⟩
  rw [hq, hp, translate, heightPt, heightPt, h₁]
  ext <;> simp
  ring

variable [NeZero (m + n)]

namespace Front

/-- **A torus front is given by the set of its northbound edges**, a set of `m` residue classes
modulo `m + n`. -/
noncomputable def northEquiv (m n : ℕ) [NeZero (m + n)] :
    Front m n ≃ {S : Finset (ZMod (m + n)) // #S = m} where
  toFun := Quotient.lift (fun p => ⟨p.north, p.card_north⟩) fun _ _ h =>
    Subtype.ext (GridPath.north_eq_of_equiv h)
  invFun S := (GridPath.ofHeight S.2 (exists_isHeight S.1).choose_spec.1).front
  left_inv := by
    rintro ⟨p⟩
    exact Quotient.sound (GridPath.equiv_iff_north_eq.2 (GridPath.north_ofHeight _ _))
  right_inv S := Subtype.ext (GridPath.north_ofHeight _ _)

theorem northEquiv_front (p : GridPath m n) : (northEquiv m n p.front).1 = p.north := rfl

/-- Every torus front has a unique representative that starts from the origin. -/
theorem existsUnique_representative (T : Front m n) :
    ∃! p : GridPath m n, p.pt 0 = 0 ∧ p.front = T := by
  obtain ⟨p, rfl⟩ : ∃ p : GridPath m n, p.front = T := Quotient.exists_rep T
  obtain ⟨b, hb, h₀⟩ := exists_isHeight p.north
  refine ⟨.ofHeight p.card_north hb, ⟨?_, ?_⟩, ?_⟩
  · simp [GridPath.ofHeight, GridPath.heightPt, h₀]
  · exact Quotient.sound (GridPath.equiv_iff_north_eq.2 (GridPath.north_ofHeight _ _))
  · rintro q ⟨hq₀, hq⟩
    have h : q.north = p.north := GridPath.equiv_iff_north_eq.1 (Quotient.exact hq)
    exact GridPath.ext (GridPath.pt_eq (h ▸ hb) (by rw [h₀, hq₀]; rfl))

end Front

/-! ### Flips of corners in coordinates -/

/-- **Flips in coordinates.** Let `K` be a set of northwestern sharp corners of a grid path `p`,
where the vertices `0` and `m + n` are identified. Then the points that arise from `p` if each
vertex `(a, b)` in `K` is replaced by `(a + 1, b - 1)` form a grid path `q`, and the front of `q` is
given by the set `flipAt p.north K`. If the vertex `0` belongs to `K`, both end points are
moved. -/
theorem GridPath.exists_flip (p : GridPath m n) {K : Finset (ZMod (m + n))}
    (hK : ∀ i ∈ K, IsNW p.north i) : ∃ q : GridPath m n, q.north = flipAt p.north K ∧
      ∀ j : Fin (m + n + 1), q.pt j =
        if ((j.val : ℕ) : ZMod (m + n)) ∈ K then p.pt j + (1, -1) else p.pt j := by
  obtain ⟨b, hb, hp⟩ := p.exists_height
  let F : Flip m n := ⟨p.north, p.card_north, K, hK⟩
  have h : F.IsLift (fun i => b i - if (i : ZMod (m + n)) ∈ K then 1 else 0) b :=
    ⟨hb, fun _ => rfl⟩
  have h₁ := h.isHeight_flipAt subset_rfl
  refine ⟨.ofHeight (Flip.card_of_mem_members (Flip.mem_members.2 ⟨K, subset_rfl, rfl⟩)) h₁,
    north_ofHeight _ _, fun j => ?_⟩
  rw [hp]
  simp only [ofHeight, heightPt, Int.cast_natCast]
  split_ifs with h₂
  · ext <;> simp <;> ring
  · simp

/-! ### Collections of noninterfering elementary flips -/

omit [NeZero (m + n)] in
theorem Flip.eq_filter_of_flipAt {F : Flip m n} {K : Finset (ZMod (m + n))}
    (hK : K ⊆ F.corners) : K = F.corners.filter (· ∈ flipAt F.north K) := by
  ext i
  rw [mem_filter, mem_flipAt]
  exact ⟨fun h => ⟨hK h, Or.inr h⟩, fun h => h.2.resolve_left fun h' => (F.isNW i h.1).2 h'.1⟩

/-- **Flips as collections of noninterfering elementary flips of a front.** Let `S` be a front, and
let `C` be a set of sharp corners of `S`, northwestern or southeastern, no two of which are
neighbours. Then there is exactly one flip with the set of corners `C` that has `S` as a member. -/
theorem existsUnique_flip {S : Finset (ZMod (m + n))} (hS : #S = m) (C : Finset (ZMod (m + n)))
    (hC : ∀ i ∈ C, IsNW S i ∨ IsSE S i) (hC' : ∀ i ∈ C, i + 1 ∉ C) :
    ∃! F : Flip m n, F.corners = C ∧ S ∈ F.members := by
  obtain ⟨b, hb, -⟩ := exists_isHeight S
  let c : ℤ → ℤ := fun i => b i +
    if (i : ZMod (m + n)) ∈ C ∧ (i : ZMod (m + n)) ∈ S then 1 else 0
  have hc : ∀ i, c i = b i +
    if (i : ZMod (m + n)) ∈ C ∧ (i : ZMod (m + n)) ∈ S then 1 else 0 := fun _ => rfl
  have hp : ∀ i, c (i + (m + n : ℕ)) = c i + m := fun i => by
    rw [hc, hc, hb.add_period, hS, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    ring
  -- the position of a corner in `C` with respect to its neighbours
  have h₁ : ∀ i : ℤ, ((i + 1 : ℤ) : ZMod (m + n)) ∈ C → (i : ZMod (m + n)) ∉ C ∧
      (((i + 1 : ℤ) : ZMod (m + n)) ∈ S ↔ (i : ZMod (m + n)) ∉ S) := fun i hi => by
    have hi' : ((i + 1 : ℤ) : ZMod (m + n)) - 1 = i := by push_cast; ring
    refine ⟨fun h => hC' _ h (by simpa using hi), ?_⟩
    have := hC _ hi
    rw [IsNW, IsSE, hi'] at this
    tauto
  have hstep : ∀ i, c i ≤ c (i + 1) ∧ c (i + 1) ≤ c i + 1 := fun i => by
    have h₂ := hb i
    have h₃ := h₁ i
    rw [hc, hc]
    split_ifs at h₂ ⊢ <;> first | omega | (exfalso; tauto)
  obtain ⟨S', hS', hcard⟩ := exists_isHeight_of_steps hp (fun i => (hstep i).1) fun i => (hstep i).2
  have hNW : ∀ i ∈ C, IsNW S' i := fun z hz => by
    obtain ⟨i, rfl⟩ := exists_int z
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    have hj : ((j + 1 : ℤ) : ZMod (m + n)) - 1 = j := by push_cast; ring
    have h₂ := h₁ j hz
    have h₃ : ((j + 1 + 1 : ℤ) : ZMod (m + n)) ∉ C := by simpa using hC' _ hz
    have h₄ := hb j
    have h₅ := hb (j + 1)
    rw [IsNW, hj, hS'.mem_iff, hS'.notMem_iff, hc, hc, hc]
    split_ifs at h₄ h₅ ⊢ <;> first | omega | (exfalso; tauto)
  let F : Flip m n := ⟨S', hcard, C, hNW⟩
  have hF : F.IsLift (fun i => c i - if (i : ZMod (m + n)) ∈ F.corners then 1 else 0) c :=
    ⟨hS', fun _ => rfl⟩
  have hmem : S ∈ F.members := by
    refine Flip.mem_members.2 ⟨C.filter (· ∈ S), filter_subset _ _, ?_⟩
    refine (hF.isHeight_flipAt (filter_subset _ _)).unique ?_
    convert hb using 2 with i
    rw [hc]
    simp only [mem_filter]
    ring
  refine ⟨F, ⟨rfl, hmem⟩, fun G ⟨hGC, hG⟩ => ?_⟩
  obtain ⟨K, hK, hKS⟩ := Flip.mem_members.1 hG
  obtain ⟨L, hL, hLS⟩ := Flip.mem_members.1 hmem
  have hKL : K = L := by
    rw [Flip.eq_filter_of_flipAt hK, Flip.eq_filter_of_flipAt hL, hKS, hLS, hGC]
  subst hKL
  obtain ⟨a, d, hGd⟩ := G.exists_isLift
  have h₂ := (hKS ▸ hGd.isHeight_flipAt hK).eq_add (hLS ▸ hF.isHeight_flipAt hL)
  refine Flip.ext (hGd.height.unique ?_) hGC
  have h₃ : c = fun i => d i + (c 0 - d 0) := funext fun i => by
    have := h₂ i
    linarith
  have h₄ := hS'.add_const (-(c 0 - d 0))
  convert h₄ using 2 with i
  rw [congrFun h₃ i]
  ring

end TopComb.TorusFront
