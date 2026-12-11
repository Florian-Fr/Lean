module

public import TopComb.Index.Sphere
public import TopComb.CW.Cells
public import TauCeti.Topology.CWComplex.Classical.RealProjective
public import TopComb.Index.Antipodal

@[expose] public section

/-!
# The hemisphere CW structure on the sphere

The regular CW structure on `Sⁿ` with two `i`-cells for each `i ≤ n` (closed hemispheres of the
great subspheres), and its closed cells, facets and cell counts (`Hemispheres.caps`,
`Hemispheres.facet_count`, `Hemispheres.count`).

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Hemispheres.lean`,
`TopologicalFLM/RegularExample.lean` (general part). `TopologicalFLM/Hemispheres.lean` adapts the
hemisphere constructions of `Topology/CWComplex/Classical/RealProjective.lean` to the sphere of
TauCeti (TauCetiProject/TauCeti @ d91980bd, Apache-2.0, copyright (c) 2026 the Tau Ceti
contributors).
-/

noncomputable section
open Set Topology Metric TauCeti.RealProjectiveSpace
namespace TopComb.Hemispheres

open Examples
open scoped Classical
variable {n : ℕ}
/-- The first `i` coordinates of a vector of `ℝⁿ⁺¹`. -/
def truncate (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin i) :=
  WithLp.toLp 2 fun j => y (Fin.castLE i.is_lt.le j)

private theorem continuous_truncate (i : Fin (n + 1)) : Continuous (truncate i) :=
  (PiLp.continuous_toLp _ _).comp <| continuous_pi fun _ => PiLp.continuous_apply _ _ _

private theorem truncate_hemispherePoint (i : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin i)) :
    truncate i (hemispherePoint n v) = v := by
  ext j
  simp [truncate, hemispherePoint_apply_of_lt v (j := Fin.castLE i.is_lt.le j) j.is_lt]

/-- For a vector whose coordinates beyond `i` vanish, the squared norm splits into that of its
first `i` coordinates and the square of coordinate `i`. -/
private theorem norm_truncate_sq_add_sq {i : Fin (n + 1)} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : ∀ j : Fin (n + 1), i < j → y j = 0) : ‖truncate i y‖ ^ 2 + y i ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_eq_sum_castLE_add i _ fun j hj => by rw [hy j hj, sq, zero_mul]]
  simp [truncate]

def point (i : Fin (n + 1)) (x : closedBall (0 : Fin i → ℝ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨hemispherePoint n ((EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm x),
    mem_sphere_zero_iff_norm.2 (norm_hemispherePoint i.is_le
      ((EuclideanSpace.equiv (Fin i) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.2
        (mem_closedBall_zero_iff.1 x.2)))⟩

def flip (b : Bool) (x : Sphere n) := if b then -x else x
@[simp] theorem flip_flip (b : Bool) (x : Sphere n) : flip b (flip b x) = x := by cases b <;> simp [flip]
theorem flip_cont (b : Bool) : Continuous (flip (n := n) b) := by cases b <;> unfold flip <;> simp <;> fun_prop
def hi (i : Fin (n+1)) (y : Sphere n) := ∀ j, i < j → y.val j = 0
def cell (i : Fin (n+1)) (b : Bool) := {y : Sphere n | 0 < (flip b y).val i ∧ hi i y}
def cap (i : Fin (n+1)) (b : Bool) := {y : Sphere n | 0 ≤ (flip b y).val i ∧ hi i y}
@[simp] theorem hi_flip (i : Fin (n+1)) (b : Bool) (y : Sphere n) : hi i (flip b y) ↔ hi i y := by
  cases b <;> simp [hi,flip]
theorem point_cap (i : Fin (n+1)) (x : CW.Disk i) : 0 ≤ (point i x).val i ∧ hi i (point i x) := by
  exact ⟨by rw [point,hemispherePoint_apply_of_eq _ rfl]; positivity,fun _ h => hemispherePoint_apply_of_gt _ h⟩
def param (i : Fin (n+1)) (b : Bool) (x : Fin i → ℝ) :=
  if h : x ∈ closedBall 0 1 then flip b (point i ⟨x,h⟩) else flip b (point i ⟨0,mem_closedBall_self zero_le_one⟩)
def inv (i : Fin (n+1)) (b : Bool) (y : Sphere n) :=
  (EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph (truncate i (flip b y).val)
theorem left (i : Fin (n+1)) (b : Bool) (x : Fin i → ℝ) (hx : x ∈ closedBall 0 1) :
    inv i b (param i b x) = x := by simp [inv,param,hx,point,truncate_hemispherePoint]
theorem trunc_sq (i : Fin (n+1)) (b : Bool) {y : Sphere n} (h : hi i y) :
    ‖truncate i (flip b y).val‖^2 + (flip b y).val i ^ 2 = 1 := by
  simpa using norm_truncate_sq_add_sq ((hi_flip i b y).mpr h)
theorem inv_mem (i : Fin (n+1)) (b : Bool) {y : Sphere n} (h : hi i y) : inv i b y ∈ closedBall 0 1 := by
  rw [inv,mem_closedBall_zero_iff,ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff]
  nlinarith [trunc_sq i b h,sq_nonneg ((flip b y).val i)]
theorem right (i : Fin (n+1)) (b : Bool) {y : Sphere n} (h : y ∈ cap i b) : param i b (inv i b y) = y := by
  rw [param,dite_eq_left (inv_mem i b h.2)]
  suffices he : point i ⟨inv i b y,inv_mem i b h.2⟩ = flip b y by rw [he,flip_flip]
  apply Subtype.ext
  simp only [point,inv,Homeomorph.symm_apply_apply]
  ext j; rcases lt_trichotomy (j : ℕ) i with l|e|g
  · rw [hemispherePoint_apply_of_lt _ l]; rfl
  · obtain rfl := Fin.ext e
    rw [hemispherePoint_apply_of_eq _ rfl,show 1-‖truncate j (flip b y).val‖^2 = (flip b y).val j^2 by linarith [trunc_sq j b h.2],
      Real.sqrt_sq h.1]
  rw [hemispherePoint_apply_of_gt _ g,((hi_flip i b y).mpr h.2) j g]

theorem param_cont (i : Fin (n+1)) (b : Bool) : ContinuousOn (param i b) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (point i) := (continuous_hemispherePoint.comp
    ((Homeomorph.continuous _).comp continuous_subtype_val)).subtype_mk _
  exact ((flip_cont b).comp hc).congr (fun x => by simp [param,x.2])
theorem inv_cont (i : Fin (n+1)) (b : Bool) : Continuous (inv i b) :=
  (Homeomorph.continuous _).comp ((continuous_truncate i).comp (continuous_subtype_val.comp (flip_cont b)))

def disk (i : Fin (n+1)) (b : Bool) : PartialEquiv (Fin i → ℝ) (Sphere n) where
  toFun := param i b
  invFun := inv i b
  source := ball 0 1
  target := cell i b
  map_source' x hx := by
    rw [param,dite_eq_left (ball_subset_closedBall hx)]
    refine ⟨?_,(hi_flip _ _ _).mpr (point_cap _ _).2⟩
    rw [flip_flip,point,hemispherePoint_apply_of_eq _ rfl]
    let v := (EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm x
    have hv : ‖v‖ < 1 := by simpa [v] using hx
    exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg v])
  map_target' y hy := by
    have h := trunc_sq i b hy.2
    have hh := sq_pos_of_pos hy.1
    simpa [inv] using (show ‖truncate i (flip b y).val‖ < 1 by nlinarith)
  left_inv' x hx := left i b x (ball_subset_closedBall hx)
  right_inv' y hy := right i b ⟨hy.1.le,hy.2⟩
theorem image_open (i : Fin (n+1)) (b : Bool) : disk i b '' ball 0 1 = cell i b :=
  (disk i b).image_source_eq_target
theorem image_closed (i : Fin (n+1)) (b : Bool) : disk i b '' closedBall 0 1 = cap i b := by
  ext y; constructor
  · rintro ⟨x,hx,rfl⟩
    change param i b x ∈ cap i b
    rw [param,dite_eq_left hx]; simpa [cap] using point_cap i ⟨x,hx⟩
  exact fun h => ⟨_,inv_mem i b h.2,right i b h⟩

def Label (n m : ℕ) := PLift (m < n+1) × Bool deriving Fintype
def idx {m : ℕ} (c : Label n m) : Fin (n+1) := ⟨m,c.1.down⟩
theorem cover {k : ℕ} (y : Sphere n) (hy : ∀ j : Fin (n+1), k ≤ j.val → y.val j = 0) :
    ∃ m < k, ∃ c : Label n m, y ∈ disk (idx c) c.2 '' closedBall 0 1 := by
  obtain ⟨i,hi,h⟩ := exists_lt_mk_mem_openCell y hy
  obtain ⟨h₁,h₂⟩ := mk_mem_openCell_iff.mp h
  have hx : ∃ b, y ∈ cap i b := by
    rcases le_total 0 (y.val i) with l|l
    · exact ⟨false,l,h₂⟩
    exact ⟨true,neg_nonneg.mpr l,h₂⟩
  obtain ⟨b,hb⟩ := hx
  exact ⟨i,hi,⟨⟨i.is_lt⟩,b⟩,(image_closed i b).symm ▸ hb⟩
theorem bound {m : ℕ} (c : Label n m) (x : Fin m → ℝ) (hx : x ∈ sphere 0 1) :
    ∀ j : Fin (n+1), m ≤ j.val → (disk (idx c) c.2 x).val j = 0 := by
  let i := idx c
  have h (y : CW.Disk i) (hy : (y.val : Fin i → ℝ) ∈ sphere 0 1) (j : Fin (n+1)) (hj : i.val ≤ j.val) :
      (point i y).val j = 0 := by
    rcases hj.eq_or_lt with e|e
    · have hv : ‖(EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph.symm y.val‖ = 1 := by simpa using hy
      rw [point,hemispherePoint_apply_of_eq _ e.symm,hv]; simp
    exact (point_cap i y).2 j e
  intro j hj
  let y : CW.Disk i := ⟨x,sphere_subset_closedBall hx⟩
  have eq := h y hx j hj
  change (param i c.2 y.val).val j = 0
  rw [param,dite_eq_left y.property]
  cases c.2 <;> simp [flip,eq]
theorem disj : (univ : Set (Σ m, Label n m)).PairwiseDisjoint
    (fun c => disk (idx c.2) c.2.2 '' ball 0 1) := by
  rintro ⟨m,⟨⟨hm⟩,b⟩⟩ _ ⟨k,⟨⟨hk⟩,c⟩⟩ _ hn
  simp only [Function.onFun,image_open]
  refine Set.disjoint_left.mpr fun y h h' => ?_
  let i : Fin (n+1) := ⟨m,hm⟩
  let j : Fin (n+1) := ⟨k,hk⟩
  change y ∈ cell i b at h
  change y ∈ cell j c at h'
  rcases lt_trichotomy m k with l|rfl|l
  · exact (h'.1.ne') (((hi_flip _ c _).mpr h.2) j l)
  · have eq : b = c := by
      have h1 := h.1; have h2 := h'.1
      cases b <;> cases c <;> simp [flip,i,j] at * <;> linarith
    subst c; exact hn rfl
  exact (h.1.ne') (((hi_flip _ b _).mpr h'.2) i l)
@[instance_reducible]
def cw (n : ℕ) : CWComplex (univ : Set (Sphere n)) :=
  CWComplex.mkFinite _ (Label n) (fun _ c => disk (idx c) c.2)
    (Filter.eventually_atTop.2 ⟨n+1,fun _ hm => ⟨fun c => absurd c.1.down (by omega)⟩⟩)
    (fun _ => inferInstance) (fun _ _ => rfl) (fun _ c => param_cont (idx c) c.2)
    (fun _ c => (inv_cont (idx c) c.2).continuousOn) disj (by
      intro m c x hx
      obtain ⟨k,hk,j,hj⟩ := cover _ (bound c x hx)
      exact mem_iUnion₂.mpr ⟨k,hk,mem_iUnion.mpr ⟨j,hj⟩⟩) (by
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨m,_,c,h⟩ := cover (k := n+1) y (by intro j hj; omega)
      exact mem_iUnion₂.mpr ⟨m,c,h⟩)
end TopComb.Hemispheres

end

@[expose] public section

noncomputable section
open Set Topology Metric
namespace TopComb.Hemispheres

open Examples
variable {n : ℕ}
local instance : CWComplex (univ : Set (Sphere n)) := cw n
theorem finite (n : ℕ) : RelCWComplex.Finite (univ : Set (Sphere n)) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨n+1,fun _ hm => ⟨fun c =>
    absurd (show Label n _ from c).1.down (by omega)⟩⟩
  finite_cell m := inferInstanceAs (Finite (Label n m))
theorem embedded (m : ℕ) (c : CW.Cell (Sphere n) m) : IsEmbedding (CW.characteristic c) := by
  let i : Label n m := c
  have hinj : Function.Injective (CW.characteristic c) := by
    intro x y h
    change param (idx i) i.2 x.val = param (idx i) i.2 y.val at h
    exact Subtype.ext ((left (idx i) i.2 _ x.2).symm.trans ((congrArg (inv (idx i) i.2) h).trans
      (left (idx i) i.2 _ y.2)))
  exact ((RelCWComplex.continuousOn m c).domRestrict.isClosedEmbedding hinj).isEmbedding

theorem caps (S : Set (Sphere n)) : S ∈ CW.closedCells _ ↔ ∃ (i : Fin (n+1)) (b : Bool), cap i b = S := by
  constructor
  · rintro ⟨m,c,rfl⟩
    let j : Label n m := c
    exact ⟨idx j,j.2,(image_closed _ _).symm⟩
  rintro ⟨i,b,rfl⟩
  exact ⟨i,(⟨i.is_lt⟩,b),image_closed i b⟩

theorem subcap (i j : Fin (n+1)) (h : i < j) (b c : Bool) : cap i b ⊆ cap j c := by
  intro x hx
  refine ⟨?_,fun k hk => hx.2 _ (h.trans hk)⟩
  have he : x.val j = 0 := hx.2 j h
  cases c <;> simp [flip,he]

def pole (i : Fin (n+1)) (b : Bool) : Sphere n := flip b ⟨EuclideanSpace.single i 1,by simp⟩
theorem pole_mem (i : Fin (n+1)) (b : Bool) : pole i b ∈ cap i b := by
  refine ⟨by simp [pole],(hi_flip _ _ _).mpr ?_⟩
  intro j hj; simp [hj.ne']
theorem pole_top (b : Bool) (i : Fin (n+1)) (c : Bool)
    (h : pole (Fin.last n) b ∈ cap i c) : i = Fin.last n ∧ b = c := by
  have eq : i = Fin.last n := by
    by_contra hn
    have hh := h.2 _ (lt_of_le_of_ne (Fin.le_last _) hn)
    cases b <;> simp [pole,flip] at hh
  subst i
  have hh := h.1
  refine ⟨rfl,?_⟩
  cases b <;> cases c <;> norm_num [pole,flip] at *

def facet (n : ℕ) (b : Bool) : CW.Facet (Sphere n) := by
  refine ⟨cap (Fin.last n) b,(caps _).mpr ⟨_,_,rfl⟩,?_⟩
  intro S hS h
  obtain ⟨j,c,rfl⟩ := (caps S).mp hS
  obtain ⟨rfl,rfl⟩ := pole_top b j c (h (pole_mem _ _))
  exact Subset.rfl

theorem facet_count (n : ℕ) : Nat.card (CW.Facet (Sphere n)) = 2 := by
  have h : Function.Bijective (facet n) := by
    constructor
    · intro b c he
      have eq : cap (Fin.last n) b = cap (Fin.last n) c := congrArg Subtype.val he
      exact (pole_top b _ c (eq ▸ pole_mem _ b)).2
    rintro ⟨S,hS⟩
    obtain ⟨i,b,rfl⟩ := (caps S).mp hS.1
    have sub : cap i b ⊆ cap (Fin.last n) b := by
      rcases (Fin.le_last i).eq_or_lt with rfl|hh
      · rfl
      exact subcap _ _ hh _ _
    exact ⟨b,Subtype.ext (Subset.antisymm (hS.2 (facet n b).property.1 sub) sub)⟩
  rw [← Nat.card_congr (Equiv.ofBijective (facet n) h)]; simp

theorem count (m : ℕ) (hm : m ≤ n) : Nat.card (CW.Cell (Sphere n) m) = 2 := by
  change Nat.card (PLift (m < n+1) × Bool) = 2
  have : Unique (PLift (m < n+1)) := ⟨⟨⟨by omega⟩⟩,fun _ => rfl⟩
  rw [Nat.card_prod,Nat.card_unique]; simp

end TopComb.Hemispheres

end

end
