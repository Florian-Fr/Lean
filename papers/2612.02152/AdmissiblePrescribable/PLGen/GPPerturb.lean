module

public import AdmissiblePrescribable.PLGen.Carriers

@[expose] public section

/-!
# Generic vertex values give general position

`exists_gp_perturb`: let `L` be a finite complex triangulating cells `C i` (of dimension
`≤ n i`) and a subcomplex `A`, full in `L`, and `h` a map affine on the simplices of `L` and
injective on those in `A`, in general position on `A`, such that simplices with a common nonempty
tail outside `A` have heads in a set where `h` is injective (`shared_tail`). Then arbitrarily
small changes of the values of `h` at the vertices outside `A` give vertex values `val` such that
every map affine on the simplices of `L` with these vertex values is in general position.

Proof. Genericity: `relBound` makes the chosen blocks of every simplex independent, and `relCore`
holds for every family of distinct small simplices (at most `d + 1` vertices); finitely many open
dense sets. General position: an `m`-fold point lies in open simplices `τ j`; on each such tuple
`piece_dimLE` bounds the dimension by that of `⋂_{small} span` plus the fibres of the large
carriers, and RCL bounds `⋂_{small} span`, with (Disj) from `disjoint_openCone_heads` and (GP-fix)
from `fixed_block_bound`.
-/

noncomputable section

open Set Finset Module Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

variable {M d : ℕ}

local notation "𝔼" => Fin M → ℝ

/-- **Generic vertex values give general position.** -/
theorem exists_gp_perturb {ι : Type*} [Finite ι] (C : ι → Set 𝔼) (n : ι → ℕ)
    (L : SimplicialComplex ℝ 𝔼) (hLf : L.faces.Finite) (hspace : ⋃ i, C i ⊆ L.space)
    (hCsub : ∀ i, IsSubOf L (C i))
    (hCdim : ∀ i, ∀ t ∈ L.faces, convexHull ℝ (t : Set 𝔼) ⊆ C i → #t ≤ n i + 1)
    (A : Set 𝔼) [DecidablePred (· ∈ A)]
    (hAfull : ∀ t ∈ L.faces, convexHull ℝ ((t.filter (· ∈ A) : Finset 𝔼) : Set 𝔼) ⊆ A)
    (h : 𝔼 → Fin d → ℝ)
    (hhaff : ∀ t ∈ L.faces, ∃ Aff : 𝔼 →ᵃ[ℝ] (Fin d → ℝ), EqOn h Aff (convexHull ℝ (t : Set 𝔼)))
    (hinjA : ∀ t ∈ L.faces, convexHull ℝ (t : Set 𝔼) ⊆ A → InjOn h (convexHull ℝ (t : Set 𝔼)))
    (hdisj : ∀ t ∈ L.faces, ∀ t' ∈ L.faces, t.filter (· ∉ A) = t'.filter (· ∉ A) →
      (t.filter (· ∉ A)).Nonempty →
      InjOn h (convexHull ℝ ((t.filter (· ∈ A) ∪ t'.filter (· ∈ A) : Finset 𝔼) : Set 𝔼)))
    (hgpA : GPOn C n h A) {ε : ℝ} (hε : 0 < ε) :
    ∃ val : 𝔼 → Fin d → ℝ, (∀ v ∈ A, val v = h v) ∧ (∀ v, dist (val v) (h v) < ε) ∧
      ∀ g : 𝔼 → Fin d → ℝ,
        (∀ t ∈ L.faces, ∃ Aff : 𝔼 →ᵃ[ℝ] (Fin d → ℝ), EqOn g Aff (convexHull ℝ (t : Set 𝔼))) →
        (∀ t ∈ L.faces, ∀ v ∈ t, g v = val v) → GPOn C n g univ := by
  classical
  -- vertices, heads, tails
  set Fs := hLf.toFinset with hFs
  set V : Finset 𝔼 := Fs.biUnion id with hV
  have hVsub : ∀ t ∈ L.faces, t ⊆ V := fun t ht v hv =>
    mem_biUnion.2 ⟨t, hLf.mem_toFinset.2 ht, hv⟩
  let σ := Subtype (FreeP A V)
  let y : 𝔼 → Fin (d + 1) → ℝ := fun v => liftw (h v) 1
  let Hd : Finset 𝔼 → Finset 𝔼 := fun t => t.filter (· ∈ A)
  let Gd : Finset 𝔼 → Finset σ := fun t => t.subtype (FreeP A V)
  -- heads are independent
  have hHface : ∀ t ∈ L.faces, (Hd t).Nonempty → Hd t ∈ L.faces := fun t ht hne =>
    L.down_closed ht (filter_subset _ _) hne
  have hindH : ∀ t ∈ L.faces, LinearIndependent ℝ fun v : ↥(Hd t) => y v := by
    intro t ht
    rcases (Hd t).eq_empty_or_nonempty with he | hne
    · have : IsEmpty ↥(Hd t) := by rw [he]; infer_instance
      exact linearIndependent_empty_type
    have hf := hHface t ht hne
    obtain ⟨Aff, hAff⟩ := hhaff _ hf
    have hinj := hinjA _ hf (hAfull t ht)
    have hli := linearIndependent_lift (L.indep hf) (A := Aff) (by
      rw [Subtype.range_coe]
      exact fun x hx x' hx' hxx' => hinj hx hx' (by rw [hAff hx, hAff hx', hxx']))
    have he : (fun v : ↥(Hd t) => y v) = fun v : ↥(Hd t) => liftw (Aff (v : 𝔼)) 1 :=
      funext fun v => by simp only [y]; rw [hAff (subset_convexHull ℝ _ v.2)]
    rw [he]; exact hli
  have hcardH : ∀ t ∈ L.faces, #(Hd t) ≤ d + 1 := fun t ht => by
    have := (hindH t ht).fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using this
  have hHG : ∀ t ∈ L.faces, #(Hd t) + #(Gd t) = #t := fun t ht => card_head_tail A V (hVsub t ht)
  -- the chosen blocks: all of a small simplex, `d + 1` vertices of a large one
  have hsel : ∀ t ∈ L.faces, ∃ T ⊆ Gd t, #(Hd t) + #T = min #t (d + 1) := by
    intro t ht
    have h1 := hHG t ht
    have h2 := hcardH t ht
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := Gd t) (n := min #t (d + 1) - #(Hd t))
      (by omega)
    exact ⟨T, hT, by omega⟩
  choose! Tsel hTsub hTcard using hsel
  -- genericity 1: the chosen blocks are independent
  have hblk : ∀ t : Finset 𝔼, ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧
      (t ∈ L.faces → ∀ p ∈ O,
        finrank ℝ ↥(Submodule.span ℝ (y '' (Hd t : Set 𝔼)) ⊔
          Submodule.span ℝ (RelCore.liftP p '' (Tsel t : Set σ))) =
          finrank ℝ ↥(Submodule.span ℝ (y '' (Hd t : Set 𝔼))) + #(Tsel t)) := by
    intro t
    by_cases ht : t ∈ L.faces
    · have hdim : ∀ _ : Unit, finrank ℝ ↥(Submodule.span ℝ (y '' (Hd t : Set 𝔼))) + #(Tsel t) ≤
          d + 1 := fun _ => by
        have := RelCore.finrank_span_image_le (K := ℝ) y (Hd t)
        have := hTcard t ht
        omega
      obtain ⟨𝓑, _, _, _, O, hO, hOd, hgood⟩ := RelCore.relBound (κ := Unit)
        (fun _ => Submodule.span ℝ (y '' (Hd t : Set 𝔼))) (fun _ => Tsel t) hdim
      exact ⟨O, hO, hOd, fun _ p hp => (hgood p hp).1 ()⟩
    · exact ⟨univ, isOpen_univ, dense_univ, fun h => absurd h ht⟩
  choose Oblk hOblk hOblkd hblkp using hblk
  -- genericity 2: RCL for every family of distinct small simplices
  set Sm := Fs.filter fun t => #t ≤ d + 1
  have hrcl : ∀ F : Finset (Finset 𝔼), ∃ O : Set (σ → Fin d → ℝ), IsOpen O ∧ Dense O ∧
      (F ⊆ Sm → ∀ hF : F.Nonempty, ∀ p ∈ O, ∀ n' : ↥F → ℕ,
        (∀ t : ↥F, #(Hd t) + #(Gd t) ≤ n' t + 1) →
        (∀ t : ↥F, (Gd t).Nonempty → LinearIndependent ℝ fun i : ↥(Hd t) => y i) →
        (∀ t t' : ↥F, Hd t = Hd t' → Gd t = Gd t' → t = t') →
        (∀ t t' : ↥F, Gd t = Gd t' → (Gd t).Nonempty → Hd t ≠ Hd t' →
          Disjoint (RelCore.openCone y (Hd t)) (RelCore.openCone y (Hd t'))) →
        (∀ B : Finset ↥F, 2 ≤ #B → (∀ t ∈ B, Gd t = ∅) →
          (∃ w, ∀ t ∈ B, w ∈ RelCore.openCone y (Hd t)) →
          finrank ℝ ↥(RelCore.capV (RelCore.headSp y fun t : ↥F => Hd t) B) +
            ∑ t ∈ B, RelCore.fib y (fun t : ↥F => Hd t) t + #B * d ≤ ∑ t ∈ B, n' t + 1 + d) →
        ∀ v, RelCore.PosPt y (fun t : ↥F => Hd t) (fun t : ↥F => Gd t) p v →
          finrank ℝ ↥(RelCore.relW (RelCore.headSp y fun t : ↥F => Hd t) (fun t : ↥F => Gd t) p) +
            ∑ t, RelCore.fib y (fun t : ↥F => Hd t) t + Fintype.card ↥F * d ≤
              ∑ t, n' t + 1 + d) := by
    intro F
    by_cases hF : F ⊆ Sm ∧ F.Nonempty
    · have : Nonempty ↥F := hF.2.coe_sort
      obtain ⟨O, hO, hOd, hgood⟩ := RelCore.relCore (κ := ↥F) y (fun t => Hd t) (fun t => Gd t)
        fun t => by
          have htS := hF.1 t.2
          rw [mem_filter] at htS
          rw [hHG t (hLf.mem_toFinset.1 htS.1)]
          exact htS.2
      exact ⟨O, hO, hOd, fun _ _ => hgood⟩
    · exact ⟨univ, isOpen_univ, dense_univ, fun h1 h2 => absurd ⟨h1, h2⟩ hF⟩
  choose Orcl hOrcl hOrcld hrclp using hrcl
  -- a generic choice near `h`
  set p₀ : σ → Fin d → ℝ := fun u => h u
  set O := (⋂ t ∈ Fs, Oblk t) ∩ ⋂ F ∈ Sm.powerset, Orcl F
  have hOo : IsOpen O := (isOpen_biInter_finset fun t _ => hOblk t).inter
    (isOpen_biInter_finset fun F _ => hOrcl F)
  have hOd : Dense O := Dense.inter_of_isOpen_left
    (PLApprox.dense_biInter_finset Fs (fun t _ => hOblk t) fun t _ => hOblkd t)
    (PLApprox.dense_biInter_finset _ (fun F _ => hOrcl F) fun F _ => hOrcld F)
    (isOpen_biInter_finset fun t _ => hOblk t)
  obtain ⟨p, hpball, hpO⟩ := hOd.inter_open_nonempty (Metric.ball p₀ ε) Metric.isOpen_ball
    ⟨p₀, Metric.mem_ball_self hε⟩
  let val : 𝔼 → Fin d → ℝ := fun v => if hv : FreeP A V v then p ⟨v, hv⟩ else h v
  refine ⟨val, fun v hv => by simp [val, FreeP, hv], fun v => ?_, fun g hgaff hgv => ?_⟩
  · by_cases hv : FreeP A V v
    · simp only [val, hv, ↓reduceDIte]
      exact lt_of_le_of_lt (dist_le_pi_dist p p₀ ⟨v, hv⟩) (Metric.mem_ball.1 hpball)
    · simp [val, hv, hε]
  -- the new vertex values on simplices
  have hpblk : ∀ t ∈ L.faces, p ∈ Oblk t := fun t ht => Set.mem_iInter₂.1 hpO.1 t (hLf.mem_toFinset.2 ht)
  set X : 𝔼 → Fin (d + 1) → ℝ := fun v => liftw (g v) 1 with hX
  have hXA : ∀ t ∈ L.faces, ∀ v ∈ Hd t, X v = y v := fun t ht v hv => by
    have hv' := mem_filter.1 hv
    simp only [hX, y, hgv t ht v hv'.1, val, FreeP, hv'.2, not_true_eq_false, and_false,
      ↓reduceDIte]
  have hXG : ∀ t ∈ L.faces, ∀ u ∈ Gd t, X u = RelCore.liftP p u := fun t ht u hu => by
    have hu' := mem_subtype.1 hu
    simp only [hX, RelCore.liftP, hgv t ht u hu', val, u.2, ↓reduceDIte]
    rfl
  have hspanface : ∀ t ∈ L.faces, Submodule.span ℝ (X '' (t : Set 𝔼)) =
      Submodule.span ℝ (y '' (Hd t : Set 𝔼)) ⊔
        Submodule.span ℝ (RelCore.liftP p '' (Gd t : Set σ)) := fun t ht => by
    rw [image_head_tail A V (hVsub t ht) X, Submodule.span_union]
    congr 2
    · exact Set.image_congr fun v hv => hXA t ht v hv
    · exact Set.image_congr fun u hu => hXG t ht u hu
  have hfinH : ∀ t ∈ L.faces, finrank ℝ ↥(Submodule.span ℝ (y '' (Hd t : Set 𝔼))) = #(Hd t) :=
    fun t ht => by
      have := finrank_span_eq_card (hindH t ht)
      rw [Fintype.card_coe] at this
      rwa [show Set.range (fun v : ↥(Hd t) => y v) = y '' (Hd t : Set 𝔼) by ext; simp] at this
  set Cs : Finset 𝔼 → Finset 𝔼 := fun t =>
    Hd t ∪ (Tsel t).map (Function.Embedding.subtype (FreeP A V)) with hCs
  have hCssub : ∀ t ∈ L.faces, Cs t ⊆ t := fun t ht => by
    refine union_subset (filter_subset _ _) fun v hv => ?_
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hv
    exact (mem_subtype.1 (hTsub t ht hu))
  have hCscard : ∀ t ∈ L.faces, #(Cs t) = #(Hd t) + #(Tsel t) := fun t ht => by
    rw [hCs, card_union_of_disjoint, card_map]
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, -, rfl⟩ := mem_map.1 hv'
    exact u.2.2 (mem_filter.1 hv).2
  have hliCs : ∀ t ∈ L.faces, LinearIndependent ℝ fun v : ↥(Cs t) => X v := fun t ht => by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_coe]
    have hr : Set.range (fun v : ↥(Cs t) => X v) =
        y '' (Hd t : Set 𝔼) ∪ RelCore.liftP p '' (Tsel t : Set σ) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨v, hv⟩, rfl⟩
        rcases Finset.mem_union.1 hv with hv | hv
        · exact Or.inl ⟨v, hv, (hXA t ht v hv).symm⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
          exact Or.inr ⟨u, hu, (hXG t ht u (hTsub t ht hu)).symm⟩
      · rintro _ (⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨⟨v, Finset.mem_union_left _ hv⟩, hXA t ht v hv⟩
        · exact ⟨⟨u, Finset.mem_union_right _ (Finset.mem_map_of_mem _ hu)⟩,
            hXG t ht u (hTsub t ht hu)⟩
    rw [hr, Submodule.span_union, hblkp t ht p (hpblk t ht), hfinH t ht, hCscard t ht]
  have hCseq : ∀ t ∈ L.faces, #t ≤ d + 1 → Cs t = t := fun t ht hsm =>
    eq_of_subset_of_card_le (hCssub t ht) (by have := hTcard t ht; have := hCscard t ht; omega)
  have hCsdiff : ∀ t ∈ L.faces, #(t \ Cs t) + min #t (d + 1) = #t := fun t ht => by
    rw [card_sdiff_of_subset (hCssub t ht), hCscard t ht, hTcard t ht]
    have := Finset.card_le_card (hCssub t ht)
    have := hCscard t ht
    have := hTcard t ht
    omega
  have hHGface : ∀ t ∈ L.faces, Gd t = ∅ → Hd t = t := fun t ht h0 =>
    eq_of_subset_of_card_le (filter_subset _ _) (by have := hHG t ht; rw [h0, Finset.card_empty] at this; omega)
  -- general position
  intro m k hm
  set T := Fintype.piFinset fun _ : Fin m => Fs
  let P : (Fin m → Finset 𝔼) → Set (Fin m → 𝔼) := fun τ =>
    {z | (∀ j, z j ∈ openS (τ j) ∧ z j ∈ C (k j)) ∧ Function.Injective z ∧ ∀ j l, g (z j) = g (z l)}
  have hcover : multiSet C g univ k ⊆ ⋃ τ ∈ (T : Set (Fin m → Finset 𝔼)), P τ := by
    intro z hz
    have hcar : ∀ j, ∃ t, t ∈ L.faces ∧ z j ∈ openS t := fun j =>
      (SimplicialComplex.existsUnique_mem_intrinsicInterior
        (hspace (mem_iUnion.2 ⟨k j, (hz.1 j).1⟩))).exists
    choose τ hτ hzτ using hcar
    refine mem_iUnion₂.2 ⟨τ, Fintype.mem_piFinset.2 fun j => hLf.mem_toFinset.2 (hτ j), ?_⟩
    exact ⟨fun j => ⟨hzτ j, (hz.1 j).1⟩, hz.2.1, hz.2.2⟩
  refine (DimLE.biUnion T.finite_toSet fun τ hτT => ?_).mono hcover le_rfl
  have hτ : ∀ j, τ j ∈ L.faces := fun j =>
    hLf.mem_toFinset.1 (Fintype.mem_piFinset.1 (mem_coe.1 hτT) j)
  rcases (P τ).eq_empty_or_nonempty with hPe | ⟨z, hz⟩
  · rw [hPe]; exact dimLE_empty _
  have hτC : ∀ j, convexHull ℝ (τ j : Set 𝔼) ⊆ C (k j) := fun j =>
    hCsub _ _ (hτ j) ⟨z j, (hz.1 j).1, (hz.1 j).2⟩
  have hcard : ∀ j, #(τ j) ≤ n (k j) + 1 := fun j => hCdim _ _ (hτ j) (hτC j)
  choose AffG hAffG using fun j => hgaff (τ j) (hτ j)
  set S := univ.filter fun j : Fin m => #(τ j) ≤ d + 1 with hS
  have hinjS : ∀ j ∈ S, ∀ l ∈ S, τ j = τ l → j = l := by
    intro j hj l hl hjl
    by_contra hne
    have hli : LinearIndependent ℝ fun v : ↥(τ j) => X v := by
      have := hliCs (τ j) (hτ j)
      rwa [hCseq (τ j) (hτ j) (mem_filter.1 hj).2] at this
    have hzl := (hz.1 l).1
    rw [← hjl] at hzl
    exact hne (hz.2.1 (eq_of_mem_openS_of_indep (hτ j) (AffG j) (hAffG j) hli (hz.1 j).1 hzl
      (hz.2.2 j l)))
  -- the bound on the small carriers (RCL)
  have hW : (finrank ℝ ↥(⨅ j ∈ S, Submodule.span ℝ (X '' (τ j : Set 𝔼))) : ℤ) ≤
      ∑ j ∈ S, (n (k j) : ℤ) + 1 + d - #S * d := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · have htop : (⨅ j ∈ S, Submodule.span ℝ (X '' (τ j : Set 𝔼))) = ⊤ := by
        rw [hSe]; simp
      rw [htop, finrank_top, Module.finrank_fin_fun, hSe]
      simp
    set F := S.image τ with hFdef
    have hFS : F ⊆ Sm := fun t ht => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
      exact mem_filter.2 ⟨hLf.mem_toFinset.2 (hτ j), (mem_filter.1 hj).2⟩
    have hFne : F.Nonempty := hSne.image τ
    have hpF : p ∈ Orcl F := Set.mem_iInter₂.1 hpO.2 F (mem_powerset.2 hFS)
    have hj : ∀ t : ↥F, ∃ j ∈ S, τ j = t.1 := fun t => mem_image.1 t.2
    choose jOf hjS hjτ using hj
    have hτface : ∀ t : ↥F, (t : Finset 𝔼) ∈ L.faces := fun t => hjτ t ▸ hτ (jOf t)
    have hHt0 : ∀ t : ↥F, Gd t = ∅ → Hd t = t := fun t h0 => hHGface t (hτface t) h0
    -- (GP-fix)
    have h5 : ∀ B : Finset ↥F, 2 ≤ #B → (∀ t ∈ B, Gd t = ∅) →
        (∃ w, ∀ t ∈ B, w ∈ RelCore.openCone y (Hd t)) →
        finrank ℝ ↥(RelCore.capV (RelCore.headSp y fun t : ↥F => Hd t) B) +
          ∑ t ∈ B, RelCore.fib y (fun t : ↥F => Hd t) t + #B * d ≤
            ∑ t ∈ B, n (k (jOf t)) + 1 + d := by
      rintro B hB2 hG0 ⟨w, hw⟩
      have hHt : ∀ b : ↥B, Hd (b : ↥F) = ((b : ↥F) : Finset 𝔼) := fun b => hHt0 b (hG0 b b.2)
      have htA : ∀ b : ↥B, convexHull ℝ (((b : ↥F) : Finset 𝔼) : Set 𝔼) ⊆ A := fun b => by
        have := hAfull _ (hτface b)
        rwa [show (((b : ↥F) : Finset 𝔼)).filter (· ∈ A) = ((b : ↥F) : Finset 𝔼) from hHt b]
          at this
      have hfb := fixed_block_bound hgpA (K := L) (β := ↥B)
        (fun b => ((b : ↥F) : Finset 𝔼)) (fun b => hτface b)
        (fun b b' hbb => Subtype.ext (Subtype.ext hbb)) (fun b => k (jOf b))
        (fun b => by rw [← hjτ (b : ↥F)]; exact hτC _) htA
        (fun b => (hhaff _ (hτface b)).choose) (fun b => (hhaff _ (hτface b)).choose_spec)
        (fun b => hinjA _ (hτface b) (htA b)) (by rwa [Fintype.card_coe])
        (w := w) (fun b => by rw [← hHt b]; exact hw b b.2)
      have hcap : RelCore.capV (RelCore.headSp y fun t : ↥F => Hd t) B =
          ⨅ b : ↥B, Submodule.span ℝ (y '' (((b : ↥F) : Finset 𝔼) : Set 𝔼)) := by
        apply le_antisymm
        · refine le_iInf fun b => (biInf_le _ b.2).trans ?_
          simp only [RelCore.headSp]; rw [hHt b]
        · refine le_iInf₂ fun t ht => (iInf_le _ ⟨t, ht⟩).trans ?_
          simp only [RelCore.headSp]; rw [hHt ⟨t, ht⟩]
      have hfib : ∑ t ∈ B, RelCore.fib y (fun t : ↥F => Hd t) t = 0 :=
        Finset.sum_eq_zero fun t _ => by
          simp only [RelCore.fib, RelCore.headSp, hfinH _ (hτface t), Nat.sub_self]
      rw [hcap, hfib, add_zero, ← Fintype.card_coe B,
        ← Finset.sum_coe_sort B fun t => n (k (jOf t))]
      exact hfb
    -- the common positive point
    set j₁ : Fin m := ⟨0, by omega⟩
    have hpos : RelCore.PosPt y (fun t : ↥F => Hd t) (fun t : ↥F => Gd t) p
        (liftw (g (z j₁)) 1) := by
      intro t
      have hzt : z (jOf t) ∈ openS t := hjτ t ▸ (hz.1 (jOf t)).1
      obtain ⟨w, hw0, hw1, hwz⟩ := (mem_openS_iff (L.indep (hτface t))).1 hzt
      obtain ⟨Aff, hAff⟩ := hgaff t (hτface t)
      refine ⟨w, fun u => w u, fun v hv => hw0 v (mem_filter.1 hv).1,
        fun u hu => hw0 u (mem_subtype.1 hu), ?_⟩
      rw [hz.2.2 j₁ (jOf t), ← hwz,
        liftw_eq_sum Aff hAff w (fun v hv => (hw0 v hv).le) hw1,
        sum_head_tail A V (hVsub _ (hτface t))]
      congr 1
      · exact Finset.sum_congr rfl fun v hv => by rw [← hXA _ (hτface t) v hv]
      · exact Finset.sum_congr rfl fun u hu => by rw [← hXG _ (hτface t) u hu]
    have hR := hrclp F hFS hFne p hpF (fun t => n (k (jOf t)))
      (fun t => by rw [hHG t (hτface t), ← hjτ t]; exact hcard (jOf t))
      (fun t _ => hindH t (hτface t))
      (fun t t' hH hG => Subtype.ext
        (eq_of_head_tail A V (hVsub _ (hτface t)) (hVsub _ (hτface t')) hH hG))
      (fun t t' hG hne hH => by
        obtain ⟨Aff, hAff⟩ := hhaff t (hτface t)
        obtain ⟨Aff', hAff'⟩ := hhaff t' (hτface t')
        refine disjoint_openCone_heads (K := L) (hHface t (hτface t)) (hHface t' (hτface t'))
          Aff Aff' (hAff.mono (convexHull_mono (coe_subset.2 (filter_subset _ _))))
          (hAff'.mono (convexHull_mono (coe_subset.2 (filter_subset _ _))))
          (hdisj t (hτface t) t' (hτface t') ?_ ?_) hH
        · rw [filter_notMem_eq_map A V (hVsub _ (hτface t)),
            filter_notMem_eq_map A V (hVsub _ (hτface t'))]
          exact congrArg (Finset.map _) hG
        · rw [filter_notMem_eq_map A V (hVsub _ (hτface t))]
          exact hne.map)
      h5 _ hpos
    -- back to the tuple
    have hrelW : RelCore.relW (RelCore.headSp y fun t : ↥F => Hd t) (fun t : ↥F => Gd t) p =
        ⨅ j ∈ S, Submodule.span ℝ (X '' (τ j : Set 𝔼)) := by
      have hb : ∀ t : ↥F, RelCore.blockSp (RelCore.headSp y fun t : ↥F => Hd t)
          (fun t : ↥F => Gd t) p t = Submodule.span ℝ (X '' ((t : Finset 𝔼) : Set 𝔼)) :=
        fun t => (hspanface t (hτface t)).symm
      simp only [RelCore.relW, hb]
      apply le_antisymm
      · exact le_iInf₂ fun j hj => iInf_le_of_le ⟨τ j, mem_image_of_mem τ hj⟩ le_rfl
      · exact le_iInf fun t => (iInf₂_le (jOf t) (hjS t)).trans (by rw [hjτ t])
    have hfib0 : ∑ t : ↥F, RelCore.fib y (fun t : ↥F => Hd t) t = 0 :=
      Finset.sum_eq_zero fun t _ => by
        simp only [RelCore.fib, RelCore.headSp, hfinH _ (hτface t), Nat.sub_self]
    have hinjOn : Set.InjOn τ S := fun j hj l hl hjl => hinjS j hj l hl hjl
    have hcardF : Fintype.card ↥F = #S := by
      rw [Fintype.card_coe, card_image_of_injOn hinjOn]
    have hsumn : ∑ t : ↥F, n (k (jOf t)) = ∑ j ∈ S, n (k j) := by
      symm
      refine Finset.sum_bij (fun j hj => ⟨τ j, mem_image_of_mem τ hj⟩) (fun _ _ => mem_univ _)
        (fun j hj l hl h => hinjS j hj l hl (congrArg Subtype.val h))
        (fun t _ => ⟨jOf t, hjS t, Subtype.ext (hjτ t)⟩) fun j hj => ?_
      have := hinjS _ (hjS ⟨τ j, mem_image_of_mem τ hj⟩) j hj (hjτ _)
      rw [this]
    rw [hrelW, hfib0, add_zero, hcardF, hsumn] at hR
    have : ((finrank ℝ ↥(⨅ j ∈ S, Submodule.span ℝ (X '' (τ j : Set 𝔼))) + #S * d : ℕ) : ℤ) ≤
        ((∑ j ∈ S, n (k j) + 1 + d : ℕ) : ℤ) := by exact_mod_cast hR
    push_cast at this
    linarith
  have hpiece := piece_dimLE (K := L) τ hτ ⟨0, by omega⟩ g AffG hAffG S (fun j => Cs (τ j))
    (fun j => hCssub _ (hτ j)) (fun j => hliCs _ (hτ j)) hW
  refine hpiece.mono (fun z hz => ⟨fun j => (hz.1 j).1, hz.2.2⟩) ?_
  -- the count
  have hdiff : ∀ j, (#(τ j \ Cs (τ j)) : ℤ) = if j ∈ S then 0 else (#(τ j) : ℤ) - (d + 1) := by
    intro j
    have := hCsdiff (τ j) (hτ j)
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, hCseq (τ j) (hτ j) (mem_filter.1 hj).2, Finset.sdiff_self,
        Finset.card_empty, Nat.cast_zero]
    · simp only [hj, ↓reduceIte]
      have hj' : ¬ #(τ j) ≤ d + 1 := fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [min_eq_right (by omega)] at this
      omega
  simp_rw [hdiff]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  set Sc := univ.filter fun j : Fin m => j ∉ S
  have hsplit : ∑ j ∈ S, (n (k j) : ℤ) + ∑ j ∈ Sc, (n (k j) : ℤ) = ∑ j, (n (k j) : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
    congr 2
    ext j; simp
  have hcardS : #S + #Sc = m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (· ∈ S)
    have e1 : (univ : Finset (Fin m)).filter (· ∈ S) = S := by ext j; simp
    rw [card_univ, Fintype.card_fin, e1] at h1
    exact h1
  have hbig : ∑ j ∈ Sc, ((#(τ j) : ℤ) - (d + 1)) ≤ ∑ j ∈ Sc, ((n (k j) : ℤ) - d) :=
    Finset.sum_le_sum fun j _ => by have := hcard j; omega
  have hr : ∑ j ∈ Sc, ((n (k j) : ℤ) - d) = ∑ j ∈ Sc, (n (k j) : ℤ) - (#Sc : ℤ) * d := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmd := congrArg (fun x : ℕ => (x : ℤ) * d) hcardS
  simp only [Nat.cast_add, add_mul] at hmd
  linarith [hbig, hr, hsplit, hmd]

end AdmissiblePrescribable.PLGen
