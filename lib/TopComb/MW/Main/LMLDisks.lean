module

public import TopComb.MW.Main.LMLMeridian
public import TopComb.MW.LML.GeneralPositionWindow
public import TopComb.Unknot.LMLHudsonDisks
public import TopComb.Unknot.BallCollapse

@[expose] public section

/-!
# Relative unknotting for two disjoint proper disks

Inside a PL ball, a prescribed homeomorphism between proper disks disjoint from a protected
proper disk extends relative to that disk and the ambient boundary in the stated dimension
range. This gives the two meridional disks over the zero-sphere in the product induction.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.MW.LML

/-- In the height box the zero normal coordinates and zero height cut out a standard disk. -/
theorem isStdBallPair_flatDisk (b c : ℕ) :
    IsStdBallPair (b+c+1) b (heightBox (b+c) (-1) 1) (heightBox (b+c) (-1) 1 ∩ flatDisk b c) := by
  let B := heightBox (b+c) (-1) 1
  let D := Cube (b+c+1)
  let s := snocL (b+c)
  have image : s '' B = D := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact snoc_mem_cube.2 hq
    · intro hx
      refine ⟨(Fin.init x, x (Fin.last _)), ?_, Fin.snoc_init_self x⟩
      apply snoc_mem_cube.1
      rwa [Fin.snoc_init_self]
  have inj : Function.Injective s := by
    intro q q' h
    rw [snocL_apply, snocL_apply] at h
    exact Prod.ext (by simpa using congrArg Fin.init h) (by simpa using congrFun h (Fin.last _))
  let e := PLEquiv.ofInjOn' ((heightBox_ball (b+c) (by norm_num : (-1:ℝ)<1)).isCompactPolyhedron')
    (isPLOn_continuousAffineMap s B) inj.injOn image
  apply isStdBallPair_iff_cube.2
  refine ⟨by omega, inter_subset_left, PairPLHomeomorphic.symm ⟨e, ?_⟩⟩
  intro q
  change (e.toHomeomorph q).val ∈ coordSub (b+c+1) b ↔ q.val ∈ B ∩ flatDisk b c
  rw [PLEquiv.ofInjOn'_apply, snocL_apply]
  constructor
  · intro h
    refine ⟨q.2, ?_, ?_⟩
    · funext i
      have eq := h (Fin.natAdd b i).castSucc (by simp)
      rw [Fin.snoc_castSucc] at eq
      exact eq
    · simpa using h (Fin.last (b+c)) (by simp)
  · rintro ⟨_, ht, hlast⟩ j
    refine Fin.lastCases (fun _ => by simpa using hlast) (fun i => ?_) j
    refine Fin.addCases (fun a ha => ?_) (fun a _ => ?_) i
    · exact (not_le_of_gt a.isLt (by simpa using ha)).elim
    · rw [Fin.snoc_castSucc]
      exact congrFun ht a

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A prescribed move of a proper `l`-disk, relative to the ambient boundary and to a disjoint
proper `b`-disk, when `n ≥ b + l + 2` and both disks have codimension at least three. -/
theorem exists_move_rel_properDisk {b l n : ℕ} (hl : 0 < l) (hd : b + l + 2 ≤ n)
    (hb : b+3 ≤ n) (hc : l+3 ≤ n) {B K X Y : Set E} (hK : IsProperBallPair n b B K)
    (hX : IsProperBallPair n l B X) (hY : IsProperBallPair n l B Y) (dis : Disjoint (X ∪ Y) K)
    (f : PLEquiv X Y) (hfix : ∀ x : X, x.val ∈ plBoundary n B → (f.toHomeomorph x).val = x.val) :
    ∃ U : PLEquiv B B, (∀ x : B, x.val ∈ plBoundary n B ∨ x.val ∈ K → U.toHomeomorph x = x) ∧
      ∀ x : X, (U.toHomeomorph ⟨x, hX.1.2.2 x.2⟩).val = (f.toHomeomorph x).val := by
  obtain ⟨c, rfl⟩ : ∃ c, n = b+c+1 := ⟨n-b-1, by omega⟩
  have hstd := unknotBallStmt_all' b (b+c+1) hb E B K hK
  obtain ⟨e, he⟩ := hstd.2.2.symm.trans (isStdBallPair_flatDisk b c).2.2
  apply diskMove_of_chart (K' := flatDisk b c) e hX hY f hfix (fun x hx => ((he x).2 hx).2)
  intro pX pY g fix
  apply exists_move_rel_flatDisk hl (by omega) hc (unknotBallStmt_all' _) pX pY
    ((dimLE_of_isPLBall pX.1.2.1).union (dimLE_of_isPLBall pY.1.2.1)) _ g fix
  refine disjoint_left.2 (fun {y} hy hf => ?_)
  rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact disjoint_left.1 dis (Or.inl hx) ((he x).1 ⟨(e.toHomeomorph x).2, hf⟩)
  · exact disjoint_left.1 dis (Or.inr hx) ((he x).1 ⟨(e.toHomeomorph x).2, hf⟩)

omit [FiniteDimensional ℝ E] in
private theorem meridianImages_disjoint {k p : ℕ} {X M N : Set E}
    (i : PLEquiv (complementaryProduct k p) X)
    {θ η : sphere (0 : Fin p → ℝ) 1} (ne : θ ≠ η)
    (m : PLEquiv (closedBall (0 : Fin (k+1) → ℝ) 1) M)
    (s : PLEquiv (closedBall (0 : Fin (k+1) → ℝ) 1) N)
    (hm : ∀ x, (m.toHomeomorph x : E) = i.toHomeomorph (meridianPoint θ x))
    (hs : ∀ x, (s.toHomeomorph x : E) = i.toHomeomorph (meridianPoint η x)) : Disjoint M N := by
  refine disjoint_left.2 (fun {z} hzM hzN => ?_)
  obtain ⟨x, ex⟩ := m.toHomeomorph.surjective ⟨z, hzM⟩
  obtain ⟨y, ey⟩ := s.toHomeomorph.surjective ⟨z, hzN⟩
  have eq : (i.toHomeomorph (meridianPoint θ x) : E) = i.toHomeomorph (meridianPoint η y) :=
    (hm x).symm.trans ((congrArg Subtype.val ex).trans ((congrArg Subtype.val ey).symm.trans (hs y)))
  exact ne (Subtype.ext (congrArg (fun w : complementaryProduct k p => w.val.2)
    (i.toHomeomorph.injective (Subtype.ext eq))))

/-- Match two distinct meridional disks simultaneously by an ambient PL homeomorphism relative
to the boundary. The other meridians are unrestricted. -/
theorem exists_match_two_meridians {k p n : ℕ} {B X Y : Set E} (hB : IsPLBallE n B)
    (range : 2*(k+1)+2 ≤ n) (hX : X ⊆ B) (hY : Y ⊆ B)
    (i : PLEquiv (complementaryProduct k p) X) (j : PLEquiv (complementaryProduct k p) Y)
    (hi : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (hj : ∀ z, (j.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (agree : ∀ z, z.val.1 ∈ sphere 0 1 → (i.toHomeomorph z : E) = j.toHomeomorph z)
    (θ η : sphere (0 : Fin p → ℝ) 1) (ne : θ ≠ η) :
    ∃ U : PLEquiv B B, (∀ z : B, z.val ∈ plBoundary n B → U.toHomeomorph z = z) ∧
      ∀ τ : sphere (0 : Fin p → ℝ) 1, τ = θ ∨ τ = η → ∀ x,
        (U.toHomeomorph ⟨i.toHomeomorph (meridianPoint τ x),
          hX (i.toHomeomorph (meridianPoint τ x)).2⟩ : E) = j.toHomeomorph (meridianPoint τ x) := by
  obtain ⟨V, vb, vθ⟩ := exists_match_meridian hB (by omega) hX hY i j hi hj agree θ
  let X' := chartImage V X
  let hX' : X' ⊆ B := V.image_subset X
  let i' := i.trans (V.restrictPair hX hX' (V.mapsPair_image X))
  have iv (z) : (i'.toHomeomorph z : E) = V.toHomeomorph ⟨i.toHomeomorph z, hX (i.toHomeomorph z).2⟩ :=
    PLEquiv.restrictPair_apply V hX hX' (V.mapsPair_image X) _
  have i'b (z) : (i'.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1 := by
    rw [iv, V.image_plBoundary hB]
    exact hi z
  have i'fix (z) (h : z.val.1 ∈ sphere 0 1) : (i'.toHomeomorph z : E) = j.toHomeomorph z :=
    (iv z).trans ((congrArg Subtype.val (vb _ ((hi z).2 h))).trans (agree z h))
  have i'θ (x) : (i'.toHomeomorph (meridianPoint θ x) : E) = j.toHomeomorph (meridianPoint θ x) :=
    (iv _).trans (vθ x)
  obtain ⟨K, m, hK, hm⟩ := exists_meridianBall hB hY j hj θ
  obtain ⟨A, a, hA, ha⟩ := exists_meridianBall hB hX' i' i'b η
  obtain ⟨C, c, hC, hc⟩ := exists_meridianBall hB hY j hj η
  have ad := meridianImages_disjoint i' ne.symm a m ha (fun x => (hm x).trans (i'θ x).symm)
  have cd := meridianImages_disjoint j ne.symm c m hc hm
  let f := a.symm.trans c
  have fc (x) : f.toHomeomorph (a.toHomeomorph x) = c.toHomeomorph x :=
    congrArg c.toHomeomorph (a.toHomeomorph.symm_apply_apply x)
  obtain ⟨W, wb, wf⟩ := exists_move_rel_properDisk (by omega) (by omega) (by omega) (by omega)
    hK hA hC (ad.union_left cd) f (by
      intro w hw
      obtain ⟨x, rfl⟩ := a.toHomeomorph.surjective w
      rw [fc, hc]
      exact (i'fix _ ((i'b _).1 ((ha x) ▸ hw))).symm.trans (ha x).symm)
  refine ⟨V.trans W, fun z hz => ?_, fun τ hτ x => ?_⟩
  · change W.toHomeomorph (V.toHomeomorph z) = z
    rw [vb z hz, wb _ (Or.inl hz)]
  · let w : B := V.toHomeomorph ⟨i.toHomeomorph (meridianPoint τ x), hX (i.toHomeomorph (meridianPoint τ x)).2⟩
    change (W.toHomeomorph w : E) = _
    rcases hτ with rfl | rfl
    · have e : w.val = (m.toHomeomorph x : E) := (vθ x).trans (hm x).symm
      exact (congrArg Subtype.val (wb w (Or.inr (e ▸ (m.toHomeomorph x).2)))).trans (vθ x)
    · have e : w = ⟨a.toHomeomorph x, hA.1.2.2 (a.toHomeomorph x).2⟩ :=
        Subtype.ext ((iv _).symm.trans (ha x).symm)
      exact (congrArg (fun u : B => (W.toHomeomorph u : E)) e).trans
        ((wf (a.toHomeomorph x)).trans ((congrArg Subtype.val (fc x)).trans (hc x)))

/-- Relative unknotting of the entire product `D^(k+1) × S^0`, including the prescribed
parametrizations of both components. -/
theorem fixedBoundaryProduct_one {k n : ℕ} {B X Y : Set E} (hB : IsPLBallE n B)
    (range : 2*(k+1)+2 ≤ n) (hX : X ⊆ B) (hY : Y ⊆ B)
    (i : PLEquiv (complementaryProduct k 1) X) (j : PLEquiv (complementaryProduct k 1) Y)
    (hi : ∀ z, (i.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (hj : ∀ z, (j.toHomeomorph z : E) ∈ plBoundary n B ↔ z.val.1 ∈ sphere 0 1)
    (agree : ∀ z, z.val.1 ∈ sphere 0 1 → (i.toHomeomorph z : E) = j.toHomeomorph z) :
    ∃ U : PLEquiv B B, (∀ z : B, z.val ∈ plBoundary n B → U.toHomeomorph z = z) ∧
      ∀ z, (U.toHomeomorph ⟨i.toHomeomorph z, hX (i.toHomeomorph z).2⟩ : E) = j.toHomeomorph z := by
  let θ : sphere (0 : Fin 1 → ℝ) 1 := ⟨fun _ => (1:ℝ), mem_sphere_iff_exists.2
    ⟨by norm_num, 0, by norm_num⟩⟩
  let η : sphere (0 : Fin 1 → ℝ) 1 := ⟨fun _ => (-1:ℝ), mem_sphere_iff_exists.2
    ⟨by norm_num, 0, by norm_num⟩⟩
  have ne : θ ≠ η := by
    intro h
    have e := congrArg (fun q : sphere (0 : Fin 1 → ℝ) 1 => q.val 0) h
    norm_num [θ, η] at e
  obtain ⟨U, hb, hu⟩ := exists_match_two_meridians hB range hX hY i j hi hj agree θ η ne
  refine ⟨U, hb, fun z => ?_⟩
  let τ : sphere (0 : Fin 1 → ℝ) 1 := ⟨z.val.2, z.2.2⟩
  obtain ⟨s, hs⟩ := (mem_sphere_iff_exists.1 τ.2).2
  have hτ : τ = θ ∨ τ = η := by
    rcases (abs_eq zero_le_one).1 hs with h | h
    · exact Or.inl (Subtype.ext (funext fun r => by rw [Subsingleton.elim r s]; exact h))
    · exact Or.inr (Subtype.ext (funext fun r => by rw [Subsingleton.elim r s]; exact h))
  exact hu τ hτ ⟨z.val.1, z.2.1⟩

end TopComb.MW.LML
