module

public import TopComb.MW.PLB.Statements
public import TopComb.PLTop.GPTransfer
public import TopComb.PLTop.Codim
public import TopComb.PLGen.LowerBound
public import TauCeti.Topology.LocallyClosed

@[expose] public section

/-!
# General position of the sliced configuration

* `TopComb.MW.L4.GP.dimLE_of_prod_closedBall`: `DimLE (A ×ˢ closedBall b δ) D → DimLE A (D - c)`
  (a finite union of affine subspaces covering a `c`-ball in a fibre contains the fibre).
* `TopComb.MW.L4.SheetsGP` (general position of the sheets inside the open cube) and its transport
  along PL embeddings of cubes, `SheetsGP.image`.
* `TopComb.MW.L4.genPos_of_sheets`: the slices of a sliced configuration whose sheets are in general
  position are in general position (`SlicedConfig.GenPos`), by exact verticality.
-/

noncomputable section

open Set Metric Module TopComb

namespace TopComb.MW.L4

namespace GP

/-- `a ↦ (a, u)` and `u ↦ (a, u)` as affine maps. -/
def inlAt {s c : ℕ} (u : Fin c → ℝ) : (Fin s → ℝ) →ᵃ[ℝ] (Fin s → ℝ) × (Fin c → ℝ) where
  toFun a := (a, u)
  linear := LinearMap.inl ℝ _ _
  map_vadd' p v := by ext <;> simp

/-- `u ↦ (a, u)`. -/
def inrAt {s c : ℕ} (a : Fin s → ℝ) : (Fin c → ℝ) →ᵃ[ℝ] (Fin s → ℝ) × (Fin c → ℝ) where
  toFun u := (a, u)
  linear := LinearMap.inr ℝ _ _
  map_vadd' p v := by ext <;> simp

theorem inrAt_injective {s c : ℕ} (a : Fin s → ℝ) : Function.Injective (inrAt (c := c) a) :=
  fun _ _ h => (Prod.ext_iff.1 h).2

/-- A subspace containing the fibre directions: its trace on the base has `c` dimensions less. -/
theorem finrank_comap_inl_add_le {s c : ℕ} (V : Submodule ℝ ((Fin s → ℝ) × (Fin c → ℝ)))
    (hV : LinearMap.range (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ)) ≤ V) :
    finrank ℝ (V.comap (LinearMap.inl ℝ (Fin s → ℝ) (Fin c → ℝ))) + c ≤ finrank ℝ V := by
  set W := V.comap (LinearMap.inl ℝ (Fin s → ℝ) (Fin c → ℝ))
  set A := W.map (LinearMap.inl ℝ (Fin s → ℝ) (Fin c → ℝ))
  set B := LinearMap.range (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ))
  have hA : finrank ℝ A = finrank ℝ W :=
    (Submodule.equivMapOfInjective _ LinearMap.inl_injective W).finrank_eq.symm
  have hB : finrank ℝ B = c := by
    rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, finrank_fin_fun]
  have hAB : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨y, -, rfl⟩, ⟨z, hz⟩⟩
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [LinearMap.inr_apply, LinearMap.inl_apply] at h1 h2
    simp only [Submodule.mem_bot, LinearMap.inl_apply, Prod.ext_iff]
    exact ⟨h1.symm, rfl⟩
  have hsup : A ⊔ B ≤ V := sup_le (Submodule.map_comap_le _ _) hV
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hAB, finrank_bot, add_zero, hA, hB] at this
  rw [← this]
  exact Submodule.finrank_mono hsup

/-- **Slicing lowers dimension**: if `A × closedBall b δ` has dimension `≤ D`, then `A` has
dimension `≤ D - c`. -/
theorem dimLE_of_prod_closedBall {s c : ℕ} {A : Set (Fin s → ℝ)} {b : Fin c → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {D : ℤ} (h : DimLE (A ×ˢ closedBall b δ) D) : DimLE A (D - c) := by
  obtain ⟨N, P, hcov, hdim⟩ := h
  -- every point of `A` has its whole fibre in one of the subspaces
  have key : ∀ a ∈ A, ∃ i, ∀ u : Fin c → ℝ, (a, u) ∈ P i := by
    intro a ha
    by_contra hno
    push Not at hno
    choose v hv using hno
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      obtain ⟨i, hi⟩ := mem_iUnion.1
        (hcov (show (a, b) ∈ A ×ˢ closedBall b δ from ⟨ha, mem_closedBall_self hδ.le⟩))
      exact hv i (by rwa [Subsingleton.elim (v i) b])
    · -- the pulled-back subspaces are proper, so of dimension `< c`; they cover a ball
      have hdimQ : DimLE (⋃ i, ((P i).comap (inrAt (c := c) a) : Set (Fin c → ℝ))) ((c : ℤ) - 1) := by
        refine ⟨N, fun i => (P i).comap (inrAt a), fun x hx => hx, fun i => ?_⟩
        show (finrank ℝ ((P i).comap (inrAt (c := c) a)).direction : ℤ) ≤ c - 1
        have hne : (P i).comap (inrAt (c := c) a) ≠ ⊤ := fun htop => hv i (by
          have : v i ∈ ((P i).comap (inrAt (c := c) a) : Set (Fin c → ℝ)) := by
            rw [htop]; exact mem_univ _
          exact this)
        have hlt : finrank ℝ ((P i).comap (inrAt (c := c) a)).direction < c := by
          rcases ((P i).comap (inrAt (c := c) a)).eq_bot_or_nonempty with hb | hb
          · rw [hb, AffineSubspace.direction_bot, finrank_bot]; exact hc
          · have hd : ((P i).comap (inrAt (c := c) a)).direction ≠ ⊤ := fun hd =>
              hne ((AffineSubspace.direction_eq_top_iff_of_nonempty hb).1 hd)
            have := Submodule.finrank_lt hd
            rwa [finrank_fin_fun] at this
        omega
      have hsub : (AffineMap.id ℝ (Fin c → ℝ)) '' ball b δ ⊆
          ⋃ i, ((P i).comap (inrAt (c := c) a) : Set (Fin c → ℝ)) := by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1
          (hcov (show (a, u) ∈ A ×ˢ closedBall b δ from ⟨ha, ball_subset_closedBall hu⟩))
        exact mem_iUnion.2 ⟨i, hi⟩
      have := PLGen.finrank_le_of_dimLE (AffineMap.id ℝ (Fin c → ℝ)) Function.injective_id
        isOpen_ball (nonempty_ball.2 hδ) hsub hdimQ
      rw [finrank_fin_fun] at this
      omega
  have hA : A ⊆ ⋃ i ∈ (univ : Set (Fin N)), {a | ∀ u : Fin c → ℝ, (a, u) ∈ P i} :=
    fun a ha => by obtain ⟨i, hi⟩ := key a ha; exact mem_biUnion (mem_univ i) hi
  refine (DimLE.biUnion finite_univ fun i _ => ?_).mono hA le_rfl
  rcases (show {a | ∀ u : Fin c → ℝ, (a, u) ∈ P i}.Nonempty ∨
      {a | ∀ u : Fin c → ℝ, (a, u) ∈ P i} = ∅ from (eq_empty_or_nonempty _).symm) with hne | he
  · obtain ⟨a₀, ha₀⟩ := hne
    have hdir : LinearMap.range (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ)) ≤ (P i).direction := by
      rintro _ ⟨u, rfl⟩
      have := AffineSubspace.vsub_mem_direction (ha₀ u) (ha₀ 0)
      simpa using this
    refine dimLE_of_subset (S := {a | ∀ u : Fin c → ℝ, (a, u) ∈ P i})
      (P := (P i).comap (inlAt (s := s) (0 : Fin c → ℝ)))
      (fun a (ha : ∀ u : Fin c → ℝ, (a, u) ∈ P i) => ha 0) ?_
    have h1 := Submodule.finrank_mono (AffineSubspace.direction_comap_le (inlAt (s := s) 0) (P i))
    have h2 := finrank_comap_inl_add_le _ hdir
    have h3 := hdim i
    have : (inlAt (s := s) (c := c) 0).linear = LinearMap.inl ℝ _ _ := rfl
    rw [this] at h1
    omega
  · rw [he]; exact dimLE_empty _

/-- **Products raise dimension by at most `c`.** -/
theorem dimLE_prod {s c : ℕ} {A : Set (Fin s → ℝ)} {k : ℤ} (h : DimLE A k) (B : Set (Fin c → ℝ)) :
    DimLE (A ×ˢ B) (k + c) := by
  obtain ⟨N, P, hA, hk⟩ := h
  refine ⟨N, fun i => (P i).prod ⊤, fun z hz => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hA hz.1)
    exact mem_iUnion.2 ⟨i, by rw [AffineSubspace.coe_prod]; exact ⟨hi, mem_univ _⟩⟩
  · have h1 := Submodule.finrank_mono (AffineSubspace.direction_prod_le (P i) (⊤ : AffineSubspace ℝ (Fin c → ℝ)))
    have h2 : (P i).direction.prod (⊤ : AffineSubspace ℝ (Fin c → ℝ)).direction ≤
        (P i).direction.map (LinearMap.inl ℝ _ _) ⊔
          (⊤ : Submodule ℝ (Fin c → ℝ)).map (LinearMap.inr ℝ _ _) := by
      rintro ⟨x, y⟩ ⟨hx, -⟩
      have : (x, y) = LinearMap.inl ℝ _ _ x + LinearMap.inr ℝ _ _ y := by simp
      rw [this]
      exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨y, trivial, rfl⟩
    have h3 := Submodule.finrank_mono h2
    have h4 := Submodule.finrank_add_le_finrank_add_finrank
      ((P i).direction.map (LinearMap.inl ℝ (Fin s → ℝ) (Fin c → ℝ)))
      ((⊤ : Submodule ℝ (Fin c → ℝ)).map (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ)))
    have h5 := Submodule.finrank_map_le (LinearMap.inl ℝ (Fin s → ℝ) (Fin c → ℝ)) (P i).direction
    have h6 := Submodule.finrank_map_le (LinearMap.inr ℝ (Fin s → ℝ) (Fin c → ℝ))
      (⊤ : Submodule ℝ (Fin c → ℝ))
    rw [finrank_top, finrank_fin_fun] at h6
    have := hk i
    push_cast
    omega

/-- **Images of open sets under injective PL maps are full-dimensional.** -/
theorem not_dimLE_image_open {m : ℕ} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] {f : (Fin m → ℝ) → F'} {V : Set (Fin m → ℝ)}
    (hf : TauCeti.IsPiecewiseAffineOn f V) (hinj : InjOn f V) {O : Set (Fin m → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) (hOV : O ⊆ V) {k : ℤ} (hk : k < m) :
    ¬ DimLE (f '' O) k := by
  intro hD
  obtain ⟨N, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  have : Nonempty O := hne.to_subtype
  obtain ⟨j, hj⟩ := TauCeti.nonempty_interior_of_iUnion_of_isLocallyClosed
    (f := fun j => ((↑) : O → Fin m → ℝ) ⁻¹' C j)
    (fun j => ((hC j).isClosed.preimage continuous_subtype_val).isLocallyClosed)
    (by
      ext x
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.1 (hcov (hOV x.2)))
  obtain ⟨x, hx⟩ := hj
  obtain ⟨W, hWo, hWeq⟩ := isOpen_induced_iff.1 (isOpen_interior (s := ((↑) : O → Fin m → ℝ) ⁻¹' C j))
  set U := W ∩ O
  have hUo : IsOpen U := hWo.inter hO
  have hxU : (x : Fin m → ℝ) ∈ U := ⟨by
    have : x ∈ ((↑) : O → Fin m → ℝ) ⁻¹' W := by rw [hWeq]; exact hx
    exact this, x.2⟩
  have hUC : U ⊆ V ∩ C j := fun y hy => by
    refine ⟨hOV hy.2, ?_⟩
    have : (⟨y, hy.2⟩ : O) ∈ ((↑) : O → Fin m → ℝ) ⁻¹' W := hy.1
    rw [hWeq] at this
    exact interior_subset this (s := ((↑) : O → Fin m → ℝ) ⁻¹' C j)
  -- the affine piece is injective
  have hAinj : Function.Injective (A j) := by
    intro y y' hyy'
    by_contra hne'
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo _ hxU
    set v := y - y'
    have hv : v ≠ 0 := sub_ne_zero.2 hne'
    set t : ℝ := ε / (2 * ‖v‖)
    have ht : 0 < t := div_pos hε (by positivity)
    have hmem : (x : Fin m → ℝ) + t • v ∈ U := hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have : t * ‖v‖ = ε / 2 := by
        simp only [t]; field_simp
      linarith)
    have hlin : (A j).linear v = 0 := by
      have := congrArg (fun z => z -ᵥ (A j) y') hyy'
      simp only [vsub_self] at this
      rw [← this]
      exact AffineMap.linear_apply_vsub (A j).toAffineMap y y'
    have h1 : f ((x : Fin m → ℝ) + t • v) = f x := by
      rw [heq j (hUC hmem), heq j (hUC hxU)]
      show (A j).toAffineMap ((x : Fin m → ℝ) + t • v) = (A j).toAffineMap x
      rw [show (x : Fin m → ℝ) + t • v = t • v +ᵥ (x : Fin m → ℝ) from add_comm _ _,
        AffineMap.map_vadd, LinearMap.map_smul]
      have : (A j).toAffineMap.linear v = 0 := hlin
      rw [this, smul_zero, zero_vadd]
    have := hinj (hUC hmem).1 (hUC hxU).1 h1
    have : t • v = 0 := by
      have h := congrArg (fun z => z - (x : Fin m → ℝ)) this
      simpa using h
    exact hv ((smul_eq_zero.1 this).resolve_left ht.ne')
  have hsub : (A j).toAffineMap '' U ⊆ f '' O := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, heq j (hUC hy)⟩
  have := PLGen.finrank_le_of_dimLE (A j).toAffineMap hAinj hUo ⟨_, hxU⟩ hsub hD
  rw [finrank_fin_fun] at this
  omega

end GP

/-- **General position of the sheets** of a family in the open unit ball of `E` (ambient
dimension `d`): the multiple-point sets have the expected dimension. -/
def SheetsGP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} (n : Fin q → ℕ)
    (d : ℕ) (G : ∀ i, (Fin (n i) → ℝ) → E) : Prop :=
  ∀ I : Finset (Fin q), I.Nonempty →
    DimLE ((⋂ i ∈ I, G i '' Cube (n i)) ∩ ball 0 1)
      (∑ i ∈ I, (n i : ℤ) - ((I.card : ℤ) - 1) * d)

/-- `GenPosFamStmt` in the language of `SheetsGP`. -/
theorem GenPosFamStmt.exists {r d : ℕ} {n : Fin r → ℕ} (h : GenPosFamStmt)
    {F : CubeFamily r d n} (hF : IsProperFamily F)
    (hpl : ∀ i, TauCeti.IsPiecewiseAffineOn (F i) (Cube (n i))) (hinj : ∀ i, InjOn (F i) (Cube (n i))) :
    ∃ F' : CubeFamily r d n, IsProperFamily F' ∧
      (∀ i, TauCeti.IsPiecewiseAffineOn (F' i) (Cube (n i))) ∧ (∀ i, InjOn (F' i) (Cube (n i))) ∧
      (∀ i, EqOn (F' i) (F i) (sphere 0 1)) ∧ SheetsGP n d F' :=
  h r d n F hF hpl hinj

/-- **Transport of general position along a PL embedding of cubes** that matches the boundary
spheres. -/
theorem SheetsGP.image {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {q d : ℕ} {n : Fin q → ℕ}
    {G : ∀ i, (Fin (n i) → ℝ) → E} (h : SheetsGP n d G)
    (hG : ∀ i, MapsTo (G i) (Cube (n i)) (closedBall 0 1)) {f : E → E'}
    (hf : TauCeti.IsPiecewiseAffineOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1))
    (hbd : ∀ z ∈ closedBall (0 : E) 1, z ∈ sphere 0 1 → f z ∈ sphere 0 1) :
    SheetsGP n d (fun i x => f (G i x)) := by
  intro I hI
  refine (DimLE.image_of_isPiecewiseAffineOn hf (inter_subset_right.trans ball_subset_closedBall)
    (h I hI)).mono ?_ le_rfl
  rintro y ⟨hy, hyb⟩
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨x₀, hx₀, rfl⟩ := mem_iInter₂.1 hy i₀ hi₀
  have hz := hG i₀ hx₀
  refine ⟨G i₀ x₀, ⟨mem_iInter₂.2 fun i hi => ?_, ?_⟩, rfl⟩
  · obtain ⟨x, hx, hxy⟩ := mem_iInter₂.1 hy i hi
    exact ⟨x, hx, hinj (hG i hx) hz hxy⟩
  · refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun e => ?_)
    have := hbd _ hz (mem_sphere_zero_iff_norm.2 e)
    rw [mem_ball_zero_iff] at hyb; rw [mem_sphere_zero_iff_norm] at this; linarith

theorem SheetsGP.congr_dim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q d d' : ℕ}
    {n : Fin q → ℕ} {G : ∀ i, (Fin (n i) → ℝ) → E} (h : SheetsGP n d G) (hd : d = d') :
    SheetsGP n d' G := hd ▸ h

/-- General position of the first `q` sheets of a `(q + 1)`-family. -/
theorem SheetsGP.castSucc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q d : ℕ}
    {n : Fin (q + 1) → ℕ} {G : ∀ i, (Fin (n i) → ℝ) → E} (h : SheetsGP n d G) :
    SheetsGP (fun j : Fin q => n j.castSucc) d (fun j => G j.castSucc) := by
  intro I hI
  have := h (I.map Fin.castSuccEmb) (hI.map)
  rw [Finset.sum_map, Finset.card_map] at this
  refine this.mono (fun y hy => ⟨mem_iInter₂.2 fun i hi => ?_, hy.2⟩) le_rfl
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  exact mem_iInter₂.1 hy.1 j hj

/-- **The slices of a sliced configuration in general position are in general position.** By
exact verticality, `(Z ∩ int) × closedBall b δ` (resp. `(Mᵢ ∩ Mⱼ ∩ int) × closedBall b δ`) lies in
the multiple-point set of the sheets; slicing lowers the dimension by `c`. -/
theorem genPos_of_sheets {q s c w : ℕ} {n : Fin q → ℕ} (S : SlicedConfig q s c n) (hq : 0 < q)
    (hgp : SheetsGP n (s + c) S.F) (hsum : ∑ i, n i + s = q * (s + c) + w) : S.GenPos w := by
  have hu1 : ∀ u ∈ closedBall S.b S.δ, ‖u‖ < 1 := fun u hu => mem_ball_zero_iff.1 (S.ball_sub hu)
  have hprod : ∀ (A : Set (Fin s → ℝ)) (I : Finset (Fin q)), (∀ x ∈ A, ∀ i ∈ I, x ∈ S.M i) →
      (A ∩ ball 0 1) ×ˢ closedBall S.b S.δ ⊆ (⋂ i ∈ I, S.F i '' Cube (n i)) ∩ ball 0 1 := by
    rintro A I hA ⟨x, u⟩ ⟨⟨hxA, hxb⟩, hu⟩
    refine ⟨mem_iInter₂.2 fun i hi => ?_, ?_⟩
    · exact (S.vert i x (ball_subset_closedBall hxb) u hu).2 (hA x hxA i hi)
    · rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.1 hxb) (hu1 u hu)
  refine ⟨?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · have hI : (Finset.univ : Finset (Fin q)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩
    have h1 := GP.dimLE_of_prod_closedBall S.δ_pos ((hgp _ hI).mono
      (hprod S.Z Finset.univ fun x hx i _ => mem_iInter.1 hx i) le_rfl)
    refine h1.mono subset_rfl (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    have : (∑ i, (n i : ℤ)) + s = q * (s + c) + w := by exact_mod_cast hsum
    push_cast
    linear_combination this
  · have hI : ({i, j} : Finset (Fin q)).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
    have h1 := GP.dimLE_of_prod_closedBall S.δ_pos ((hgp _ hI).mono
      (hprod (S.M i ∩ S.M j) {i, j} fun x hx k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hx.1
        · rw [Finset.mem_singleton.1 hk]; exact hx.2) le_rfl)
    refine h1.mono (by rw [inter_assoc]) (le_of_eq ?_)
    rw [Finset.sum_pair hij, Finset.card_pair hij]
    push_cast
    ring
  · -- the sheet-level pairs
    have hI : ({i, j} : Finset (Fin q)).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
    refine (hgp _ hI).mono (fun z hz => ⟨mem_iInter₂.2 fun k hk => ?_, hz.2⟩) (le_of_eq ?_)
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hz.1.1
      · rw [Finset.mem_singleton.1 hk]; exact hz.1.2
    · rw [Finset.sum_pair hij, Finset.card_pair hij]
      push_cast
      ring

/-- **An apex for the cone in `Mᵢ`**: a point of `Mᵢ` in the open cube that lies on no other slice.
Otherwise `Mᵢ ∩ int` would be covered by the `Mᵢ ∩ Mⱼ`, of dimension `< mᵢ`, and by verticality the
image of an open set of the cube under the injective PL sheet `σᵢ` would have dimension `< nᵢ`. -/
theorem exists_apex {q s c w : ℕ} {n : Fin q → ℕ} (S : SlicedConfig q s c n) (hgen : S.GenPos w)
    (hZne : S.Z.Nonempty) (hZb : ∀ x ∈ S.Z, x ∈ ball 0 1) (hW : ∀ i, n i + w + 3 ≤ s + c)
    (i : Fin q) : ∃ p ∈ S.M i ∩ ball 0 1, ∀ j, j ≠ i → p ∉ S.M j := by
  classical
  by_contra hno
  push Not at hno
  -- `Mᵢ ∩ int` has dimension `< mᵢ`
  have hMi : DimLE (S.M i ∩ ball 0 1) ((n i : ℤ) - c - 1) := by
    have hsub : S.M i ∩ ball 0 1 ⊆ ⋃ j ∈ ((Finset.univ.erase i : Finset (Fin q)) : Set (Fin q)),
        S.M i ∩ S.M j ∩ ball 0 1 := fun x hx => by
      obtain ⟨j, hji, hxj⟩ := hno x hx
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩))
        ⟨⟨hx.1, hxj⟩, hx.2⟩
    refine (DimLE.biUnion (Finset.finite_toSet _) fun j hj => ?_).mono hsub le_rfl
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    refine (hgen.2.1 i j hji.symm).mono subset_rfl ?_
    have := hW j
    omega
  -- the sheet over the slab
  have hFc : ContinuousOn (S.F i) (ball 0 1) := (S.pl i).continuousOn.mono ball_subset_closedBall
  set O : Set (Fin (n i) → ℝ) := ball 0 1 ∩ S.F i ⁻¹' (ball 0 1 ×ˢ ball S.b S.δ)
  have hOo : IsOpen O := hFc.isOpen_inter_preimage isOpen_ball (isOpen_ball.prod isOpen_ball)
  have hb1 : ‖S.b‖ < 1 := mem_ball_zero_iff.1 (S.ball_sub (mem_closedBall_self S.δ_pos.le))
  have hOne : O.Nonempty := by
    obtain ⟨z, hz⟩ := hZne
    obtain ⟨y, hy, hyz⟩ := mem_iInter.1 hz i
    have hzb := mem_ball_zero_iff.1 (hZb z hz)
    have hn : ‖S.F i y‖ < 1 := by rw [hyz, Prod.norm_def]; exact max_lt hzb hb1
    refine ⟨y, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun e => ?_), ?_⟩
    · have := ((S.proper i).2 y hy).2 (mem_sphere_zero_iff_norm.2 e)
      rw [mem_sphere_zero_iff_norm] at this; linarith
    · show S.F i y ∈ ball 0 1 ×ˢ ball S.b S.δ
      rw [hyz]; exact ⟨mem_ball_zero_iff.2 hzb, mem_ball_self S.δ_pos⟩
  have himg : S.F i '' O ⊆ (S.M i ∩ ball 0 1) ×ˢ univ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hx, hu⟩ := hy.2
    refine ⟨⟨?_, hx⟩, mem_univ _⟩
    show ((S.F i y).1, S.b) ∈ S.F i '' Cube (n i)
    exact (S.vert i _ (ball_subset_closedBall hx) _ (ball_subset_closedBall hu)).1
      ⟨y, ball_subset_closedBall hy.1, rfl⟩
  have hD := (GP.dimLE_prod hMi (univ : Set (Fin c → ℝ))).mono himg le_rfl
  exact GP.not_dimLE_image_open (S.pl i) (S.inj i) hOo hOne (fun y hy => ball_subset_closedBall hy.1)
    (k := (n i : ℤ) - c - 1 + c) (by linarith) hD

end TopComb.MW.L4
