module

public import TopComb.MW.LML.FixedSplitLevel
public import TopComb.MW.LML.FixedSplitLeg
public import TopComb.MW.LML.FixedCollar
public import TopComb.MW.LML.TubeZero
public import TopComb.MW.LML.ZeroSphere

@[expose] public section

/-!
# The two-disk fixed-sheet neighborhood in dimension zero

For the given two annular arcs, choose a generic apex between the two endpoint
heights and make the endpoint tubes small on their respective sides. A single
regular neighborhood of their union gives two balls and their common dividing
face. That face is disjoint from the entire moving slice.
-/

noncomputable section
open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {d ni nr : ℕ} {D : SurgeryData d ni nr 0}
variable {A : (Fin 1 → ℝ) × ℝ → Fin nr → ℝ}

/-- The fixed ball, its two halves and their common face for arbitrary LML
input at zero. The wide ribbon extends the original tube pointwise. -/
theorem exists_splitCollaredTube_zero (D : SurgeryData d ni nr 0)
    (hA : IsPiecewiseAffineOn A (CubeBd 1 ×ˢ Icc 0 1)) (hi : InjOn A (CubeBd 1 ×ˢ Icc 0 1))
    (hend : ∀ x ∈ CubeBd 1, A (x,1) = D.u x)
    (hm : MapsTo A (CubeBd 1 ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) (hd : 3 ≤ ni+nr-d) :
    ∃ (T : ExtendedTube D A) (C : CollaredTube T.toParametrizedTube)
      (ℓ : (Fin nr → ℝ) →L[ℝ] ℝ) (a : Fin nr → ℝ),
      ℓ (D.u (ZeroSphere.pole false)) < ℓ a ∧ ℓ a < ℓ (D.u (ZeroSphere.pole true)) ∧
      SplitBallAt C.ballSet ℓ a D.M := by
  classical
  let θ (b : Bool) : CubeBd 1 := ⟨ZeroSphere.pole b,ZeroSphere.pole_mem b⟩
  have hn : θ false ≠ θ true := fun h => Bool.false_ne_true (ZeroSphere.pole_inj (congrArg Subtype.val h))
  obtain ⟨ℓ,a,ha,h₀,h₁,hinj,hfree⟩ := exists_splitFixedArc D hd (θ false) (θ true) hn
  let W := fun z : Fin 1 → ℝ => if ZeroSphere.side z then ℓ ⁻¹' Ioi (ℓ a) else ℓ ⁻¹' Iio (ℓ a)
  have hWo (z : Fin 1 → ℝ) : IsOpen (W z) := by
    dsimp [W]
    split
    · exact isOpen_Ioi.preimage ℓ.continuous
    · exact isOpen_Iio.preimage ℓ.continuous
  have hW (b : Bool) : W (θ b) = if b then ℓ ⁻¹' Ioi (ℓ a) else ℓ ⁻¹' Iio (ℓ a) := by
    simp only [W,θ,ZeroSphere.side_pole]
  have hWz (z : Fin 1 → ℝ) (hz : z ∈ CubeBd 1) : A (z,1) ∈ W z := by
    rw [hend z hz,← ZeroSphere.pole_side hz]
    change D.u (θ _) ∈ W (θ _)
    rw [hW]
    cases ZeroSphere.side z
    · exact h₀
    · exact h₁
  obtain ⟨T,hT⟩ := exists_extendedTube_zero_in D hA hi hend hm hd W (fun z _ => hWo z) hWz
  let U := T.toParametrizedTube
  let L (b : Bool) := U.fixedLeg (θ b) a
  have hmer (b : Bool) {p : Fin nr → ℝ} (hp : p ∈ U.meridianDisk (θ b)) : p ∈ W (θ b) := by
    obtain ⟨⟨x,y⟩,⟨rfl : x = (θ b).val,hy⟩,rfl⟩ := hp
    exact hT _ (θ b).2 _ (closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3) hy)
  have hneg (z : Fin nr → ℝ) (hz : z ∈ U.meridianDisk (θ false)) : ℓ z < ℓ a := by
    have h := hmer false hz
    rw [hW] at h
    exact h
  have hpos (z : Fin nr → ℝ) (hz : z ∈ U.meridianDisk (θ true)) : ℓ a < ℓ z := by
    have h := hmer true hz
    rw [hW] at h
    exact h
  have hf (b : Bool) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) := (hfree (θ b) (θ b).2 t ht).2.1
  obtain ⟨hLc,hLi,hLs⟩ := U.fixedLeg_geometry (θ false) hend (-ℓ) ha (neg_lt_neg h₀)
    (fun z hp => neg_lt_neg (hneg z hp)) hinj (hf false)
  obtain ⟨hRc,hRi,hRs⟩ := U.fixedLeg_geometry (θ true) hend ℓ ha h₁
    hpos hinj (hf true)
  have hsort (z) (hz : z ∈ L false) : z = a ∨ ℓ z < ℓ a :=
    (hLs z hz).imp_right neg_lt_neg_iff.1
  have hmeet : L true ∩ L false ⊆ {a} := by
    rintro z ⟨hr,hl⟩
    rcases hsort z hl with e|s
    · exact e
    · exact (hRs z hr).resolve_right (not_lt_of_gt s)
  have hfull := hLc.union_right (isCompactPolyhedron_of_collapses_point hRc).isClosed hmeet
  rw [union_eq_right.2 hRc.subset] at hfull
  let Z := L false ∪ L true
  have hZ : Collapses Z {a} := hfull.trans hRc
  have htube {p} (hp : p ∈ U.tube '' tubeDomain 0 D.q') :
      ∃ b, p ∈ U.meridianDisk (θ b) := by
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ := hp
    exact ⟨ZeroSphere.side x,⟨(x,y),⟨(ZeroSphere.pole_side hx).symm,hy⟩,rfl⟩⟩
  have hcontact (b : Bool) {p : Fin nr → ℝ} (hp : p ∈ L b) (hm' : p ∈ D.M) :
      p ∈ U.tube '' tubeDomain 0 D.q' := by
    rcases hp with ⟨⟨x,y⟩,⟨rfl : x = (θ b).val,hy⟩,rfl⟩|⟨z,(rfl : z=D.u (θ b)),t,ht,rfl⟩
    · exact ⟨(θ b,y),⟨(θ b).2,hy⟩,rfl⟩
    · rcases ht.2.eq_or_lt with rfl|ht'
      · refine ⟨(θ b,0),⟨(θ b).2,mem_closedBall_self (by norm_num)⟩,?_⟩
        simpa [hend _ (θ b).2] using U.ray (θ b) 0 ⟨by norm_num,by norm_num⟩
      · exact (hf b t ⟨ht.1,ht'⟩ hm').elim
  have hOff (b : Bool) (p) (hp : p ∈ L b) : (p,(0 : Fin (d-nr) → ℝ)) ∉ D.Ξ := by
    rcases hp with ⟨⟨x,y⟩,⟨rfl : x = (θ b).val,hy⟩,rfl⟩|⟨z,(rfl : z=D.u (θ b)),t,ht,rfl⟩
    · exact U.off _ ⟨(θ b).2,hy⟩
    · rcases ht.2.eq_or_lt with rfl|ht'
      · simpa using disjoint_left.1 D.u_Ξ (mem_image_of_mem _ (θ b).2)
      · exact (hfree _ (θ b).2 t ⟨ht.1,ht'⟩).2.2
  let hsp : FixedSpine U :=
    { carrier := Z
      collapse := ⟨a,hZ.subset rfl,hZ⟩
      inside := union_subset hLi hRi
      off := fun p hp => hp.elim (hOff false p) (hOff true p)
      trace := by
        ext p
        constructor
        · exact fun ⟨h,hy⟩ => h.elim (fun hl => hcontact false hl hy) (fun hr => hcontact true hr hy)
        · intro hp
          obtain ⟨b,hb⟩ := htube hp
          refine ⟨?_,?_⟩
          · cases b
            · exact Or.inl (Or.inl hb)
            · exact Or.inr (Or.inl hb)
          · obtain ⟨z,hz,rfl⟩ := hp
            exact (U.mapsTo hz).1 }
  have haM : a ∉ D.M := by simpa using hf false 0 ⟨le_rfl,zero_lt_one⟩
  have hdir : ∃ w, 0 < ℓ w := ⟨D.u (θ true)-a,by rw [map_sub,sub_pos]; exact h₁⟩
  obtain ⟨C,hC⟩ := hsp.exists_collaredTube_with T hd (fun N => SplitBallAt N ℓ a D.M) (by
    intro f hfn
    exact eventually_splitBallAt ha ℓ hdir (L:=L false) (R:=L true) hLc hRc hLi hRi hsort hRs
      D.M_mfd.1.isClosed haM hfn)
  exact ⟨T,C,ℓ,a,h₀,h₁,hC⟩

end TopComb.MW.LinearFrame.LML
