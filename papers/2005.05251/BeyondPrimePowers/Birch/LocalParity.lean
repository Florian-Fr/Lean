module

public import BeyondPrimePowers.Birch.LocalTransport

@[expose] public section

/-!
# The local majority cocycle

On a convex neighborhood the three majority bits add to zero. One retained index agrees with
all three edge majorities, and its angle increments telescope.
-/

namespace BeyondPrimePowers.Birch.Drawing.Viewpoint

open Finset Set TopComb.Planar
open scoped unitInterval

noncomputable section

variable {N q : ℕ} {D : Drawing N} {x y z : ℂ}

/-- Transport chosen by majority among the indices surviving at both endpoints. -/
def majorityBit (X : D.Viewpoint q x) (Y : D.Viewpoint q y) (η : Path x y) : ZMod 2 :=
  let W := X.commonIndices Y ∅
  if W.card < 2 * (W.filter (fun i => X.pathBit Y η i = 1)).card then 1 else 0

@[simp] theorem majorityBit_symm (X : D.Viewpoint q x) (Y : D.Viewpoint q y) (η : Path x y) :
    Y.majorityBit X η.symm = X.majorityBit Y η := by
  simp [majorityBit, commonIndices, union_comm Y.labels.removed X.labels.removed]

@[simp] theorem majorityBit_refl (X : D.Viewpoint q x) : X.majorityBit X (Path.refl x) = 0 := by
  simp [majorityBit]

private theorem card_filter_le_add_sdiff {V : Type*} [DecidableEq V] (s t : Finset V)
    (ht : t ⊆ s) (p : V → Prop) [DecidablePred p] :
    (s.filter p).card ≤ (t.filter p).card + (s \ t).card := by
  have he : s = t ∪ (s \ t) := (union_sdiff_of_subset ht).symm
  calc
    (s.filter p).card = ((t ∪ (s \ t)).filter p).card := congrArg (fun u => (u.filter p).card) he
    _ ≤ (t.filter p).card + ((s \ t).filter p).card := by rw [filter_union]; exact Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add_left (card_filter_le _ _) _

private theorem card_commonIndices_sdiff_le (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (excluded : Finset (Fin (N + 1))) :
    ((X.commonIndices Y ∅) \ (X.commonIndices Y excluded)).card ≤ excluded.card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi₀,hi₁⟩ := mem_sdiff.mp hi
  obtain ⟨hix,hiy,_⟩ := (X.mem_commonIndices Y _ i).mp hi₀
  by_contra he
  exact hi₁ ((X.mem_commonIndices Y _ i).mpr ⟨hix,hiy,he⟩)

private theorem commonIndices_subset (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (excluded : Finset (Fin (N + 1))) :
    X.commonIndices Y excluded ⊆ X.commonIndices Y ∅ := by
  intro i hi
  obtain ⟨hix,hiy,_⟩ := (X.mem_commonIndices Y _ i).mp hi
  exact (X.mem_commonIndices Y _ i).mpr ⟨hix,hiy,notMem_empty i⟩

/-- The estimate for the local majority remains valid on the chosen region's retained indices. -/
theorem majorityBit_bound (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (hN : N + 1 = 3 * q) (hq : 2 ≤ q) {U : Set ℂ} (L : D.LocalRegion U)
    (η : Path x y) (hη : ∀ t, η t ∈ U) :
    2 * ((X.commonIndices Y L.omitted).filter
      (fun i => X.pathBit Y η i ≠ X.majorityBit Y η)).card ≤ X.budget + Y.budget := by
  obtain ⟨k,hk⟩ := X.exists_pathBit_majority Y hN hq L η hη
  let W := X.commonIndices Y ∅
  let T := X.commonIndices Y L.omitted
  let bit (i) := X.pathBit Y η i
  have hW : T ⊆ W := commonIndices_subset X Y _
  have hs := card_commonIndices_sdiff_le X Y L.omitted
  have hc := X.commonIndices_card_lower Y L.omitted hN hq L.card_omitted
  have ho := L.card_omitted
  change q + 1 + (1 - L.omitted.card) + X.budget + Y.budget ≤ T.card at hc
  have hCard : T.card ≤ W.card := Finset.card_le_card hW
  have he : X.majorityBit Y η = k := by
    change (if W.card < 2 * (W.filter (fun i => bit i = 1)).card then 1 else 0) = k
    have h₁ (k : ZMod 2) : (W.filter (fun i => bit i ≠ k)).card ≤
        (T.filter (fun i => bit i ≠ k)).card + L.omitted.card :=
      (card_filter_le_add_sdiff W T hW _).trans (Nat.add_le_add_left hs _)
    rcases bit_eq_zero_or_one k with rfl | rfl
    · have he : W.filter (fun i => bit i = 1) = W.filter (fun i => bit i ≠ 0) := by
        ext i
        rcases bit_eq_zero_or_one (bit i) with h | h <;> simp [h]
      rw [he]
      have hm := h₁ 0
      change 2 * (T.filter (fun i => bit i ≠ 0)).card ≤ _ at hk
      exact ite_eq_right (by omega)
    · have hm := h₁ 1
      have he : W \ W.filter (fun i => bit i = 1) = W.filter (fun i => bit i ≠ 1) := by
        ext i
        simp only [Finset.mem_sdiff, mem_filter]
        tauto
      have hp := card_sdiff_add_card_eq_card (filter_subset (fun i => bit i = 1) W)
      rw [he] at hp
      change 2 * (T.filter (fun i => bit i ≠ 1)).card ≤ _ at hk
      exact ite_eq_left (by omega)
  rwa [he]

/-- A convex region avoiding a point admits a continuous lift of the direction to that point. -/
private theorem direction_lift_on_convex {U : Set ℂ} (hU : Convex ℝ U)
    (a : U) (p : ℂ) (hp : p ∉ U) :
    ∃ A : C(U, ℝ), ∀ u : U, Circle.exp (A u) =
      direction (p - u.val) (sub_ne_zero.mpr (fun h => hp (h.symm ▸ u.prop))) := by
  let diff : C(I × U, ℂ) :=
    ⟨fun t => p - AffineMap.lineMap a.val t.2.val (t.1.val : ℝ),
      by simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; fun_prop⟩
  have hd (t : I × U) : diff t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact hp (h.symm ▸ hU.segment_subset a.prop t.2.prop (lineMap_mem_segment ℝ _ _ t.1.prop))
  let F := diff.normalizeToCircle hd
  have hF (t : I × U) : F t = direction (diff t) (hd t) := (direction_eq_normalize diff hd t).symm
  let A₀ : C(U, ℝ) := ContinuousMap.const _ (principalLift (F (0,a))).val
  have h₀ (u : U) : F (0,u) = Circle.exp (A₀ u) := by
    change F (0,u) = Circle.exp (principalLift (F (0,a))).val
    rw [(principalLift (F (0,a))).prop, hF, hF]
    apply Circle.ext
    simp [diff]
  let G := Circle.isCoveringMap_exp.liftHomotopy F A₀ h₀
  refine ⟨⟨fun u => G (1,u), by fun_prop⟩,?_⟩
  intro u
  change Circle.exp (G (1,u)) = _
  rw [show Circle.exp (G (1,u)) = F (1,u) from
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F A₀ h₀) (1,u), hF]
  apply Circle.ext
  simp [diff]

private theorem vertexTransport_cycle (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (Z : D.Viewpoint q z) {U : Set ℂ} (hU : Convex ℝ U)
    (η : Path x y) (θ : Path y z) (ζ : Path z x) (i : Fin (N + 1))
    (hi : D.vertex i ∉ U) (hη : ∀ t, η t ∈ U) (hθ : ∀ t, θ t ∈ U) (hζ : ∀ t, ζ t ∈ U) :
    X.pathBit Y η i + Y.pathBit Z θ i + Z.pathBit X ζ i = 0 := by
  have hx : x ∈ U := η.source ▸ hη 0
  obtain ⟨A,hA⟩ := direction_lift_on_convex hU ⟨x,hx⟩ (D.vertex i) hi
  let liftPath (u v : ℂ) (γ : Path u v) (hγ : ∀ t, γ t ∈ U) (t : I) :=
    A ⟨γ t,hγ t⟩
  have hcont (u v : ℂ) (γ : Path u v) (hγ : ∀ t, γ t ∈ U) :
      Continuous (liftPath u v γ hγ) := by
    exact A.continuous.comp (γ.continuous.subtype_mk hγ)
  have hav (u v : ℂ) (γ : Path u v) (hγ : ∀ t, γ t ∈ U) (t : I) : D.vertex i ≠ γ t :=
    fun h => hi (h ▸ hγ t)
  have hang (u v : ℂ) (γ : Path u v) (hγ : ∀ t, γ t ∈ U) :
      Circle.angleChange (movingDirectionPath γ (D.vertex i) (hav u v γ hγ)) =
        A ⟨v,γ.target ▸ hγ 1⟩ - A ⟨u,γ.source ▸ hγ 0⟩ := by
    rw [Circle.angleChange_eq_sub _ (hcont u v γ hγ) (fun t => hA ⟨γ t,hγ t⟩)]
    congr 1 <;> apply congrArg A <;> exact Subtype.ext (by first | exact γ.target | exact γ.source)
  let m := D.vertexTransport X.offTrace Y.offTrace η X.lifts Y.lifts i (hav x y η hη)
  let n := D.vertexTransport Y.offTrace Z.offTrace θ Y.lifts Z.lifts i (hav y z θ hθ)
  let l := D.vertexTransport Z.offTrace X.offTrace ζ Z.lifts X.lifts i (hav z x ζ hζ)
  have hzInt : m + n + l = 0 := by
    apply Int.cast_injective (α := ℝ)
    apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    simp only [Int.cast_add, Int.cast_zero, zero_mul, add_mul, m,n,l,Drawing.vertexTransport,
      ← angleIncrement_spec]
    rw [hang x y η hη, hang y z θ hθ, hang z x ζ hζ]
    ring
  rw [X.pathBit_of_avoids Y η i (hav x y η hη), Y.pathBit_of_avoids Z θ i (hav y z θ hθ),
    Z.pathBit_of_avoids X ζ i (hav z x ζ hζ)]
  have he := congrArg (Int.cast : ℤ → ZMod 2) hzInt
  simpa only [Int.cast_add, Int.cast_zero] using he

/-- The three path majorities telescope inside one convex local region. -/
theorem majorityBit_cycle (X : D.Viewpoint q x) (Y : D.Viewpoint q y) (Z : D.Viewpoint q z)
    (hN : N + 1 = 3 * q) (hq : 2 ≤ q) {U : Set ℂ} (L : D.LocalRegion U) (hU : Convex ℝ U)
    (η : Path x y) (θ : Path y z) (ζ : Path z x)
    (hη : ∀ t, η t ∈ U) (hθ : ∀ t, θ t ∈ U) (hζ : ∀ t, ζ t ∈ U) :
    X.majorityBit Y η + Y.majorityBit Z θ + Z.majorityBit X ζ = 0 := by
  let removed := X.labels.removed ∪ Y.labels.removed ∪ Z.labels.removed ∪ L.omitted
  let W := Finset.univ \ removed
  let bad₁ := (X.commonIndices Y L.omitted).filter (fun i => X.pathBit Y η i ≠ X.majorityBit Y η)
  let bad₂ := (Y.commonIndices Z L.omitted).filter (fun i => Y.pathBit Z θ i ≠ Y.majorityBit Z θ)
  let bad₃ := (Z.commonIndices X L.omitted).filter (fun i => Z.pathBit X ζ i ≠ Z.majorityBit X ζ)
  have hbad₁ : 2 * bad₁.card ≤ X.budget + Y.budget := X.majorityBit_bound Y hN hq L η hη
  have hbad₂ : 2 * bad₂.card ≤ Y.budget + Z.budget := Y.majorityBit_bound Z hN hq L θ hθ
  have hbad₃ : 2 * bad₃.card ≤ Z.budget + X.budget := Z.majorityBit_bound X hN hq L ζ hζ
  have hRemoved : removed.card ≤
      X.labels.removed.card + Y.labels.removed.card + Z.labels.removed.card + L.omitted.card := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have hWC : W.card + removed.card = 3 * q := by
    simpa only [card_univ, Fintype.card_fin, hN] using card_sdiff_add_card_eq_card (subset_univ removed)
  have hCard : (bad₁ ∪ bad₂ ∪ bad₃).card < W.card := by
    have hu := Finset.card_union_le (bad₁ ∪ bad₂) bad₃
    have hv := Finset.card_union_le bad₁ bad₂
    have := X.removed_add_budget
    have := Y.removed_add_budget
    have := Z.removed_add_budget
    have := L.card_omitted
    omega
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card hCard
  have hi' : i ∉ X.labels.removed ∧ i ∉ Y.labels.removed ∧ i ∉ Z.labels.removed ∧ i ∉ L.omitted := by
    have hh := (mem_sdiff.mp hi).2
    simpa [removed, not_or] using hh
  obtain ⟨hiX,hiY,hiZ,hiL⟩ := hi'
  have he₁ : X.pathBit Y η i = X.majorityBit Y η := by
    by_contra h
    exact hn (mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨(X.mem_commonIndices Y _ _).mpr ⟨hiX,hiY,hiL⟩,h⟩)))
  have he₂ : Y.pathBit Z θ i = Y.majorityBit Z θ := by
    by_contra h
    exact hn (mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨(Y.mem_commonIndices Z _ _).mpr ⟨hiY,hiZ,hiL⟩,h⟩)))
  have he₃ : Z.pathBit X ζ i = Z.majorityBit X ζ := by
    by_contra h
    exact hn (mem_union_right _ (mem_filter.mpr
      ⟨(Z.mem_commonIndices X _ _).mpr ⟨hiZ,hiX,hiL⟩,h⟩))
  rw [← he₁, ← he₂, ← he₃]
  exact vertexTransport_cycle X Y Z hU η θ ζ i (L.vertex_outside i hiL) hη hθ hζ

/-- The majority bit depends only on the endpoints within a convex local region. -/
theorem majorityBit_eq_of_convex (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (hN : N + 1 = 3 * q) (hq : 2 ≤ q) {U : Set ℂ} (L : D.LocalRegion U) (hU : Convex ℝ U)
    (η θ : Path x y) (hη : ∀ t, η t ∈ U) (hθ : ∀ t, θ t ∈ U) :
    X.majorityBit Y η = X.majorityBit Y θ := by
  have h := majorityBit_cycle X Y X hN hq L hU η θ.symm (Path.refl x) hη
    (fun t => hθ (unitInterval.symm t)) (fun _ => η.source ▸ hη 0)
  simp only [majorityBit_symm, majorityBit_refl, add_zero] at h
  simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_left h


/-- The straight path between two viewpoints. -/
def chord (x y : ℂ) : Path x y :=
  Path.ofLine (f := AffineMap.lineMap x y)
    (by change ContinuousOn (fun t : ℝ => t • (y - x) + x) _; fun_prop) (by simp) (by simp)

theorem chord_mem_convex {U : Set ℂ} (hU : Convex ℝ U) (hx : x ∈ U) (hy : y ∈ U) (t : I) :
    chord x y t ∈ U :=
  hU.segment_subset hx hy (lineMap_mem_segment ℝ _ _ t.prop)

@[simp] theorem chord_symm (x y : ℂ) : (chord x y).symm = chord y x := by
  apply Path.ext
  funext t
  change AffineMap.lineMap x y ((unitInterval.symm t : I) : ℝ) = AffineMap.lineMap y x (t : ℝ)
  rw [unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]

@[simp] theorem chord_refl (x : ℂ) : chord x x = Path.refl x := by
  apply Path.ext
  funext t
  exact AffineMap.lineMap_same_apply x (t : ℝ)

/-- The bit used on a straight grid edge. -/
def chordBit (X : D.Viewpoint q x) (Y : D.Viewpoint q y) : ZMod 2 :=
  X.majorityBit Y (chord x y)

@[simp] theorem chordBit_symm (X : D.Viewpoint q x) (Y : D.Viewpoint q y) :
    Y.chordBit X = X.chordBit Y := by
  unfold chordBit
  rw [← chord_symm, majorityBit_symm]

@[simp] theorem chordBit_refl (X : D.Viewpoint q x) : X.chordBit X = 0 := by
  simp [chordBit]

/-- The two routes across a grid cell have equal parity when its corners lie in one convex
local region. -/
theorem chordBit_cell {w : ℂ} (A : D.Viewpoint q w) (B : D.Viewpoint q x)
    (C : D.Viewpoint q y) (E : D.Viewpoint q z) (hN : N + 1 = 3 * q) (hq : 2 ≤ q)
    {U : Set ℂ} (L : D.LocalRegion U) (hU : Convex ℝ U)
    (hw : w ∈ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    A.chordBit B + B.chordBit E = A.chordBit C + C.chordBit E := by
  have hAB := majorityBit_cycle A B E hN hq L hU (chord w x) (chord x z) (chord z w)
    (chord_mem_convex hU hw hx) (chord_mem_convex hU hx hz) (chord_mem_convex hU hz hw)
  have hAC := majorityBit_cycle A C E hN hq L hU (chord w y) (chord y z) (chord z w)
    (chord_mem_convex hU hw hy) (chord_mem_convex hU hy hz) (chord_mem_convex hU hz hw)
  exact add_right_cancel (hAB.trans hAC.symm)

end

end BeyondPrimePowers.Birch.Drawing.Viewpoint
