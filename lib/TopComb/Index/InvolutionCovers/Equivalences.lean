module

public import Mathlib.Data.List.TFAE
public import TopComb.BorsukUlam
public import TopComb.Index.InvolutionCovers.Defs
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.UrysohnsLemma

/-!
# Covers of a space with an involution: equivalences

* `TopComb.InvolutionCovers.tfae`: **for a normal space `X` with a continuous involution and an
  integer `n ≥ 0` the fifteen properties of `TopComb.Index.InvolutionCovers.Defs` are equivalent**.
  The involution may have fixed points.
* The single implications are separate theorems. Normality is needed for five of them only:
  `ClosedSeveredBound.openSeveredBound`, `OpenSeveredBound.hasHalvings`,
  `NoSmallCover.closedSeveredBound`, `ClosedSeveredIntersection.openSeveredIntersection` and
  `AntipodesIdentified.closedSeveredBound`.
* `TopComb.InvolutionCovers.antipodesIdentified_of_map`: if there is an equivariant map from the
  sphere `S^n` to `X`, then the last property holds. So for a normal space `X` all of them hold
  (`TopComb.InvolutionCovers.closedSeveredBound_sphere` is an example).

## References

* P. Bacon, *Equivalent formulations of the Borsuk–Ulam theorem*, Canad. J. Math. 18 (1966),
  492–502.
-/

@[expose] public section

open Set Function

namespace TopComb.InvolutionCovers

variable {X : Type*} [TopologicalSpace X] {τ : X → X} {n : ℕ}

/-! ### Iterates of the involution -/

omit [TopologicalSpace X] in
theorem iterate_even (hi : Involutive τ) {i : ℕ} (h : Even i) (x : X) : τ^[i] x = x := by
  rw [hi.iterate_even h, id]

omit [TopologicalSpace X] in
theorem iterate_odd (hi : Involutive τ) {i : ℕ} (h : Odd i) (x : X) : τ^[i] x = τ x := by
  rw [hi.iterate_odd h]

/-! ### Severed sets and shrinking -/

/-- **Shrinking of severed covers**: a finite cover of a normal space by open severed sets has a
shrinking by closed severed sets. -/
theorem exists_closed_severed_subset [NormalSpace X] (hτ : Continuous τ) (hi : Involutive τ)
    {ι : Type*} [Finite ι] {S : ι → Set X} (hS : ∀ i, IsOpen (S i) ∧ IsSevered τ (S i))
    (hcov : ⋃ i, S i = univ) :
    ∃ C : ι → Set X, (∀ i, IsClosed (C i) ∧ IsSevered τ (C i)) ∧ (∀ i, C i ⊆ S i) ∧
      ⋃ i, C i = univ := by
  obtain ⟨K, hK, hKc, hKS⟩ := exists_iUnion_eq_closed_subset (fun i => (hS i).1)
    (fun _ => toFinite _) hcov
  refine ⟨fun i => K i ∪ τ ⁻¹' K i, fun i => ?_, fun i => ?_, ?_⟩
  · have hcl : IsClosed (K i ∪ τ ⁻¹' K i) := (hKc i).union ((hKc i).preimage hτ)
    refine ⟨hcl, ?_⟩
    obtain ⟨H, hH, hSH, hd⟩ := (isSevered_iff_of_isOpen hτ hi (hS i).1).1 (hS i).2
    rw [isSevered_iff_of_isClosed hcl]
    have hτH : ∀ x, τ x ∈ τ ⁻¹' H ↔ x ∈ H := fun x => by rw [mem_preimage, hi]
    have hsub : K i ∪ τ ⁻¹' K i ⊆ H ∪ τ ⁻¹' H := by
      rw [← hSH]
      refine union_subset (hKS i) ?_
      rw [← (hS i).2.preimage_eq hi]
      exact preimage_mono (hKS i)
    refine ⟨(K i ∪ τ ⁻¹' K i) \ τ ⁻¹' H, hcl.sdiff (hH.preimage hτ), ?_, ?_⟩
    · ext x
      have hx : x ∈ H → τ x ∉ H := fun h => disjoint_left.1 hd h
      simp only [mem_union, mem_sdiff, mem_preimage, hi x]
      tauto
    · rw [disjoint_left]
      rintro x ⟨hx, hx1⟩ ⟨hx2, hx3⟩
      rw [hτH] at hx3
      exact (hsub hx).elim hx3 hx1
  · refine union_subset (hKS i) ?_
    rw [← (hS i).2.preimage_eq hi]
    exact preimage_mono (hKS i)
  · exact univ_subset_iff.1 (hK.symm.subset.trans (iUnion_mono fun i => subset_union_left))

/-- (2.1): `C_n` implies `O_n` in a normal space. -/
theorem ClosedSeveredBound.openSeveredBound [NormalSpace X] (hτ : Continuous τ)
    (hi : Involutive τ) (h : ClosedSeveredBound τ n) : OpenSeveredBound τ n := by
  intro r S hS hcov
  obtain ⟨C, hC, -, hCcov⟩ := exists_closed_severed_subset hτ hi hS hcov
  exact h r C hC hCcov

/-- (2.17): `H_n` implies `J_n` in a normal space. -/
theorem ClosedSeveredIntersection.openSeveredIntersection [NormalSpace X] (hτ : Continuous τ)
    (hi : Involutive τ) (h : ClosedSeveredIntersection τ n) : OpenSeveredIntersection τ n := by
  classical
  intro 𝒮 h𝒮 hcov
  obtain ⟨C, hC, hCS, hCcov⟩ := exists_closed_severed_subset hτ hi (S := fun S : 𝒮 => S.1)
    (fun S => h𝒮 S.1 S.2) (by rw [← hcov, sUnion_eq_iUnion]; rfl)
  obtain ⟨𝒯, h𝒯, hcard, x, hx⟩ := h (Finset.univ.image C) (fun S hS => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hS
    exact hC i) (by simpa using hCcov)
  have h1 : ∀ T ∈ 𝒯, ∃ S : 𝒮, C S = T := fun T hT => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h𝒯 hT)
    exact ⟨i, hi⟩
  have : Nonempty 𝒮 := by
    obtain ⟨T, hT⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_eq n.succ_pos hcard.symm)
    exact ⟨(h1 T hT).choose⟩
  choose! f hf using h1
  refine ⟨𝒯.image fun T => (f T).1, fun S hS => ?_, ?_, x, fun S hS => ?_⟩
  · obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS
    exact (f T).2
  · rw [Finset.card_image_of_injOn, hcard]
    intro T hT T' hT' hTT'
    rw [← hf T hT, ← hf T' hT', Subtype.ext hTT']
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
    refine hCS _ ?_
    rw [hf T hT]
    exact hx T hT

/-- (2.18): `J_n` implies `O_n`. -/
theorem OpenSeveredIntersection.openSeveredBound (h : OpenSeveredIntersection τ n) :
    OpenSeveredBound τ n := by
  classical
  intro r S hS hcov
  obtain ⟨𝒯, h𝒯, hcard, -⟩ := h (Finset.univ.image S) (fun T hT => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hT
    exact hS i) (by simpa using hcov)
  rw [← hcard]
  exact (Finset.card_le_card h𝒯).trans (Finset.card_image_le.trans (by simp))

/-! ### Iterated halving -/

/-- (2.2): `Y_{n+1}` implies `Y_n`. -/
theorem HasHalvings.of_succ {A : Set X} (hA : IsClosed A) (hA' : τ ⁻¹' A = A)
    (h : HasHalvings τ (n + 1) A) : HasHalvings τ n A := by
  have h1 := h A hA (by rw [hA', union_self])
  rwa [hA', inter_self] at h1

theorem HasHalvings.nonempty {A : Set X} (hA : IsClosed A) (hA' : τ ⁻¹' A = A)
    (h : HasHalvings τ n A) : A.Nonempty := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (h.of_succ hA hA')

/-- The intersection of a closed set with its translate is closed and invariant. -/
theorem isClosed_inter_preimage (hτ : Continuous τ) (hi : Involutive τ) {F : Set X}
    (hF : IsClosed F) :
    IsClosed (F ∩ τ ⁻¹' F) ∧ τ ⁻¹' (F ∩ τ ⁻¹' F) = F ∩ τ ⁻¹' F := by
  refine ⟨hF.inter (hF.preimage hτ), ?_⟩
  rw [preimage_inter, ← preimage_comp, hi.comp_self, preimage_id, inter_comm]

/-- An invariant closed set without `n` iterated halvings is covered by `n` open severed sets. -/
theorem exists_open_severed_of_not_hasHalvings [NormalSpace X] (hτ : Continuous τ)
    (hi : Involutive τ) {A : Set X} (hA : IsClosed A) (hA' : τ ⁻¹' A = A)
    (h : ¬ HasHalvings τ n A) :
    ∃ S : Fin n → Set X, (∀ i, IsOpen (S i) ∧ IsSevered τ (S i)) ∧ A ⊆ ⋃ i, S i := by
  induction n generalizing A with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, (not_nonempty_iff_eq_empty.1 h).subset.trans
      (empty_subset _)⟩
  | succ n ih =>
    simp only [HasHalvings, not_forall] at h
    obtain ⟨F, hF, hFA, h⟩ := h
    obtain ⟨hF1, hF2⟩ := isClosed_inter_preimage hτ hi hF
    obtain ⟨S, hS, hcov⟩ := ih hF1 hF2 h
    have hSo : IsOpen (⋃ i, S i) := isOpen_iUnion fun i => (hS i).1
    have hSτ : ∀ x, τ x ∈ ⋃ i, S i ↔ x ∈ ⋃ i, S i := fun x => by
      simp only [mem_iUnion]
      exact exists_congr fun i => by rw [← mem_preimage, (hS i).2.preimage_eq hi]
    -- the part of `F` outside of the sets is disjoint from its translate
    have hKcl : IsClosed (F \ ⋃ i, S i) := hF.sdiff hSo
    have hd : Disjoint (F \ ⋃ i, S i) (τ ⁻¹' (F \ ⋃ i, S i)) :=
      disjoint_left.2 fun x hx hx' => hx.2 (hcov ⟨hx.1, hx'.1⟩)
    obtain ⟨V, W, hV, hW, hFV, hFW, hVW⟩ := normal_separation hKcl (hKcl.preimage hτ) hd
    have hU : IsOpen (V ∩ τ ⁻¹' W) := hV.inter (hW.preimage hτ)
    have hFU : F \ ⋃ i, S i ⊆ V ∩ τ ⁻¹' W := fun x hx =>
      ⟨hFV hx, hFW (by rwa [mem_preimage, hi])⟩
    have hUo : IsOpen (V ∩ τ ⁻¹' W ∪ τ ⁻¹' (V ∩ τ ⁻¹' W)) := hU.union (hU.preimage hτ)
    refine ⟨Fin.cons (V ∩ τ ⁻¹' W ∪ τ ⁻¹' (V ∩ τ ⁻¹' W)) S, ?_, fun x hx => ?_⟩
    · refine Fin.forall_fin_succ.2 ⟨⟨hUo, (isSevered_iff_of_isOpen hτ hi hUo).2
        ⟨_, hU, rfl, disjoint_left.2 fun x hx hx' => ?_⟩⟩, hS⟩
      exact disjoint_left.1 hVW hx'.1 hx.2
    · by_cases hxS : x ∈ ⋃ i, S i
      · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxS
        exact mem_iUnion.2 ⟨i.succ, hxi⟩
      · refine mem_iUnion.2 ⟨0, ?_⟩
        rw [← hFA] at hx
        exact hx.imp (fun h => hFU ⟨h, hxS⟩) fun h => hFU ⟨h, fun h' => hxS ((hSτ x).1 h')⟩

/-- (2.3): `O_n` implies `Y_n` in a normal space. -/
theorem OpenSeveredBound.hasHalvings [NormalSpace X] (hτ : Continuous τ) (hi : Involutive τ)
    (h : OpenSeveredBound τ n) : HasHalvings τ n univ := by
  by_contra h1
  obtain ⟨S, hS, hcov⟩ := exists_open_severed_of_not_hasHalvings hτ hi isClosed_univ rfl h1
  exact absurd (h n S hS (univ_subset_iff.1 hcov)) (by omega)

/-! ### Closed sets without antipodal pairs -/

/-- `A_n` for closed invariant subsets. -/
private theorem complementaryPoint_aux (hτ : Continuous τ) (hi : Involutive τ) {A : Set X}
    (hA : IsClosed A) (hA' : τ ⁻¹' A = A) (h : HasHalvings τ n A) {S : Fin (n + 2) → Set X}
    (hS : ∀ i, IsClosed (S i)) (hcov : A ⊆ ⋃ i, S i)
    (hd : ∀ x ∈ A, ∀ i, x ∈ S i → τ x ∉ S i) (j : Fin (n + 1)) :
    ∃ p ∈ A, (∀ i ≤ j.castSucc, p ∈ S i) ∧ ∀ i, j.castSucc < i → τ p ∈ S i := by
  have hAτ : ∀ x, τ x ∈ A ↔ x ∈ A := fun x => by rw [← mem_preimage, hA']
  induction n generalizing A with
  | zero =>
    obtain ⟨x, hx⟩ := h
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨k, hxk⟩ := mem_iUnion.1 (hcov ((hAτ x).2 hx))
    have hik : i ≠ k := fun h => hd x hx i hxi (h ▸ hxk)
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have key : ∀ y ∈ A, y ∈ S 0 → τ y ∈ S 1 →
        ∃ p ∈ A, (∀ i ≤ (0 : Fin 1).castSucc, p ∈ S i) ∧
          ∀ i, (0 : Fin 1).castSucc < i → τ p ∈ S i := fun y hy h0 h1 =>
      ⟨y, hy, Fin.forall_fin_two.2 ⟨fun _ => h0, fun h => absurd h (by decide)⟩,
        Fin.forall_fin_two.2 ⟨fun h => absurd h (lt_irrefl _), fun _ => h1⟩⟩
    have h2 : ∀ i k : Fin 2, i ≠ k → i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 := by decide
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h2 i k hik
    · exact key x hx hxi hxk
    · exact key _ ((hAτ x).2 hx) hxk (by rwa [hi])
  | succ n ih =>
    -- the case of `j ≤ n`
    have key : ∀ S : Fin (n + 1 + 2) → Set X, (∀ i, IsClosed (S i)) → A ⊆ ⋃ i, S i →
        (∀ x ∈ A, ∀ i, x ∈ S i → τ x ∉ S i) → ∀ j : Fin (n + 1),
        ∃ p ∈ A, (∀ i ≤ j.castSucc.castSucc, p ∈ S i) ∧
          ∀ i, j.castSucc.castSucc < i → τ p ∈ S i := by
      intro S hS hcov hd j
      let U : Set X := (⋃ i : Fin (n + 1), S i.castSucc.castSucc) ∩
        τ ⁻¹' (⋃ i : Fin (n + 2), S i.castSucc) ∪ S (Fin.last _)
      let F : Set X := A ∩ U
      have hU : IsClosed U := ((isClosed_iUnion_of_finite fun i => hS _).inter
        ((isClosed_iUnion_of_finite fun i => hS _).preimage hτ)).union (hS _)
      have hF : IsClosed F := hA.inter hU
      have hFA : F ∪ τ ⁻¹' F = A := by
        have h1 : τ ⁻¹' F ⊆ A := fun x hx => (hAτ x).1 hx.1
        refine (union_subset inter_subset_left h1).antisymm fun x hx => ?_
        have hx' := (hAτ x).2 hx
        obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov hx)
        obtain ⟨k, hxk⟩ := mem_iUnion.1 (hcov hx')
        have hik : i ≠ k := fun h => hd x hx i hxi (h ▸ hxk)
        induction i using Fin.lastCases with
        | last => exact .inl ⟨hx, .inr hxi⟩
        | cast i =>
          induction k using Fin.lastCases with
          | last => exact .inr ⟨hx', .inr hxk⟩
          | cast k =>
            induction i using Fin.lastCases with
            | last =>
              induction k using Fin.lastCases with
              | last => exact (hik rfl).elim
              | cast k =>
                exact .inr ⟨hx', .inl ⟨mem_iUnion.2 ⟨k, hxk⟩, mem_iUnion.2 ⟨_, by rwa [hi]⟩⟩⟩
            | cast i => exact .inl ⟨hx, .inl ⟨mem_iUnion.2 ⟨i, hxi⟩, mem_iUnion.2 ⟨k, hxk⟩⟩⟩
      obtain ⟨hF1, hF2⟩ := isClosed_inter_preimage hτ hi hF
      let S' : Fin (n + 2) → Set X := fun i =>
        S i.castSucc ∩ {x | i = Fin.last _ → x ∈ S (Fin.last _)}
      have hS' : ∀ i, IsClosed (S' i) := fun i => by
        by_cases h : i = Fin.last _
        · simpa [S', h] using (hS _).inter (hS _)
        · simpa [S', h] using hS _
      have hcov' : F ∩ τ ⁻¹' F ⊆ ⋃ i, S' i := by
        rintro x ⟨⟨hxA, hxU⟩, hxA', hxU'⟩
        have h1 : ∀ i : Fin (n + 1), x ∈ S i.castSucc.castSucc → x ∈ ⋃ i, S' i := fun i hxi =>
          mem_iUnion.2 ⟨i.castSucc, hxi, fun h => absurd h (Fin.castSucc_lt_last _).ne⟩
        rcases hxU with ⟨hxU, -⟩ | hxl
        · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
          exact h1 i hxi
        · rcases hxU' with ⟨-, hxU'⟩ | hxl'
          · obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU'
            rw [hi] at hxi
            induction i using Fin.lastCases with
            | last => exact mem_iUnion.2 ⟨_, hxi, fun _ => hxl⟩
            | cast i => exact h1 i hxi
          · exact (hd x hxA _ hxl hxl').elim
      obtain ⟨p, hp, hp1, hp2⟩ := ih hF1 hF2 (h F hF hFA) hS' hcov'
        (fun x hx i hxi hxi' => hd x hx.1.1 _ hxi.1 hxi'.1) j
        (fun x => by rw [← mem_preimage, hF2])
      refine ⟨p, hp.1.1, fun i hij => ?_, fun i hij => ?_⟩
      · induction i using Fin.lastCases with
        | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last _))
        | cast i => exact (hp1 i (Fin.castSucc_le_castSucc_iff.1 hij)).1
      · induction i using Fin.lastCases with
        | last => exact (hp2 (Fin.last _) (Fin.castSucc_lt_last _)).2 rfl
        | cast i => exact (hp2 i (Fin.castSucc_lt_castSucc_iff.1 hij)).1
    induction j using Fin.lastCases with
    | cast j => exact key S hS hcov hd j
    | last =>
      obtain ⟨p, hp, hp1, hp2⟩ := key (Fin.cons (S (Fin.last _)) fun i => S i.castSucc)
        (Fin.forall_fin_succ.2 ⟨hS _, fun i => hS _⟩) (fun x hx => by
          obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov hx)
          induction i using Fin.lastCases with
          | last => exact mem_iUnion.2 ⟨0, hxi⟩
          | cast i => exact mem_iUnion.2 ⟨i.succ, hxi⟩)
        (fun x hx => Fin.forall_fin_succ.2 ⟨hd x hx _, fun i => hd x hx _⟩) 0
      refine ⟨τ p, (hAτ p).2 hp, fun i hij => ?_, fun i hij => ?_⟩
      · induction i using Fin.lastCases with
        | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last _))
        | cast i => exact hp2 i.succ (Fin.succ_pos i)
      · obtain rfl : i = Fin.last _ := by
          refine Fin.eq_last_of_not_lt fun h => ?_
          have h1 : (n + 1 : ℕ) < i := hij
          have h2 : (i : ℕ) < n + 2 := h
          omega
        rw [hi]
        exact hp1 0 le_rfl

/-- (2.4): `Y_n` implies `A_n`. -/
theorem HasHalvings.complementaryPoint (hτ : Continuous τ) (hi : Involutive τ)
    (h : HasHalvings τ n univ) : ComplementaryPoint τ n := by
  intro S hS hcov hd j
  obtain ⟨p, -, hp⟩ := complementaryPoint_aux hτ hi isClosed_univ rfl h hS hcov.symm.subset
    (fun x _ i hx hx' => disjoint_left.1 (hd i) hx hx') j
  exact ⟨p, hp⟩

/-- (2.5): `A_n` implies `L_n`. -/
theorem ComplementaryPoint.noSmallCover (h : ComplementaryPoint τ n) : NoSmallCover τ n := by
  intro S hS hd hcov
  obtain ⟨p, -, hp⟩ := h (Fin.snoc S ∅ : Fin (n + 2) → Set X)
    (Fin.forall_fin_succ'.2 ⟨by simpa using hS, by simp⟩)
    (univ_subset_iff.1 (hcov.symm.subset.trans (iUnion_subset fun i x hx =>
      mem_iUnion.2 ⟨i.castSucc, by simpa using hx⟩)))
    (Fin.forall_fin_succ'.2 ⟨by simpa using hd, by simp⟩) (Fin.last n)
  simpa using hp (Fin.last _) (Fin.castSucc_lt_last _)

/-- `F_n` for closed invariant subsets. -/
private theorem alternatingCover_aux (hτ : Continuous τ) (hi : Involutive τ) {A : Set X}
    (hA : IsClosed A) (hA' : τ ⁻¹' A = A) (h : HasHalvings τ n A) {m : ℕ} {S : Fin m → Set X}
    (hS : ∀ i, IsClosed (S i)) (hcov : A ⊆ ⋃ i, S i)
    (hd : ∀ x ∈ A, ∀ i, x ∈ S i → τ x ∉ S i) :
    ∃ k : Fin (n + 2) → Fin m, StrictMono k ∧ ∃ x ∈ A, ∀ i, τ^[i] x ∈ S (k i) := by
  have hAτ : ∀ x, τ x ∈ A ↔ x ∈ A := fun x => by rw [← mem_preimage, hA']
  have hpair : ∀ x ∈ A, ∃ i k, i ≠ k ∧ x ∈ S i ∧ τ x ∈ S k := fun x hx => by
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨k, hxk⟩ := mem_iUnion.1 (hcov ((hAτ x).2 hx))
    exact ⟨i, k, fun h => hd x hx i hxi (h ▸ hxk), hxi, hxk⟩
  induction n generalizing A S with
  | zero =>
    obtain ⟨x, hx⟩ := h
    have key : ∀ y ∈ A, ∀ i k, i < k → y ∈ S i → τ y ∈ S k →
        ∃ k : Fin 2 → Fin m, StrictMono k ∧ ∃ x ∈ A, ∀ i, τ^[i] x ∈ S (k i) :=
      fun y hy i k hik h0 h1 => ⟨![i, k], by simpa [Fin.strictMono_iff_lt_succ] using hik, y, hy,
        Fin.forall_fin_two.2 ⟨h0, h1⟩⟩
    obtain ⟨i, k, hik, hxi, hxk⟩ := hpair x hx
    rcases hik.lt_or_gt with h | h
    · exact key x hx i k h hxi hxk
    · exact key _ ((hAτ x).2 hx) k i h hxk (by rwa [hi])
  | succ n ih =>
    let F : Set X := A ∩ ⋃ i, S i ∩ τ ⁻¹' ⋃ k ∈ Ioi i, S k
    have hU (i : Fin m) : IsClosed (S i ∩ τ ⁻¹' ⋃ k ∈ Ioi i, S k) :=
      (hS i).inter (((toFinite (Ioi i)).isClosed_biUnion fun k _ => hS k).preimage hτ)
    have hF : IsClosed F := hA.inter (isClosed_iUnion_of_finite hU)
    have hFA : F ∪ τ ⁻¹' F = A := by
      have h1 : τ ⁻¹' F ⊆ A := fun x hx => (hAτ x).1 hx.1
      refine (union_subset inter_subset_left h1).antisymm fun x hx => ?_
      obtain ⟨i, k, hik, hxi, hxk⟩ := hpair x hx
      rcases hik.lt_or_gt with h | h
      · exact .inl ⟨hx, mem_iUnion.2 ⟨i, hxi, mem_iUnion₂.2 ⟨k, h, hxk⟩⟩⟩
      · exact .inr ⟨(hAτ x).2 hx, mem_iUnion.2 ⟨k, hxk, mem_iUnion₂.2 ⟨i, h, by rwa [hi]⟩⟩⟩
    obtain ⟨hF1, hF2⟩ := isClosed_inter_preimage hτ hi hF
    have hcov' : F ∩ τ ⁻¹' F ⊆ ⋃ i, S i ∩ τ ⁻¹' ⋃ k ∈ Ioi i, S k := fun x hx => hx.1.2
    have hd' : ∀ x ∈ F ∩ τ ⁻¹' F, ∀ i, x ∈ S i ∩ τ ⁻¹' ⋃ k ∈ Ioi i, S k →
        τ x ∉ S i ∩ τ ⁻¹' ⋃ k ∈ Ioi i, S k := fun x hx i hxi hxi' =>
      hd x hx.1.1 i hxi.1 hxi'.1
    have hFτ : ∀ x, τ x ∈ F ∩ τ ⁻¹' F ↔ x ∈ F ∩ τ ⁻¹' F := fun x => by
      rw [← mem_preimage, hF2]
    obtain ⟨k, hk, x, hx, hxk⟩ := ih hF1 hF2 (h F hF hFA) hU hcov' hd' hFτ fun x hx => by
      obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov' hx)
      obtain ⟨k, hxk⟩ := mem_iUnion.1 (hcov' ((hFτ x).2 hx))
      exact ⟨i, k, fun h => hd' x hx i hxi (h ▸ hxk), hxi, hxk⟩
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (hxk (Fin.last _)).2
    refine ⟨Fin.snoc k l, ?_, x, hx.1.1, Fin.forall_fin_succ'.2 ⟨fun i => ?_, ?_⟩⟩
    · refine Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_succ'.2 ⟨fun i => ?_, ?_⟩)
      · have h1 := hk (Fin.castSucc_lt_succ (i := i))
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact h1
      · simpa [Fin.succ_last] using hl
    · simpa using (hxk i).1
    · simpa [iterate_succ_apply'] using hxl

/-- A strictly monotone map gives a bound for the number of indices. -/
private theorem le_of_strictMono {a m : ℕ} {k : Fin a → Fin m} (hk : StrictMono k) : a ≤ m := by
  simpa using Fintype.card_le_of_injective k hk.injective

/-- (2.7): `Y_n` implies `F_n`. -/
theorem HasHalvings.alternatingCover (hτ : Continuous τ) (hi : Involutive τ)
    (h : HasHalvings τ n univ) : AlternatingCover τ n := by
  intro m S hS hcov hd
  obtain ⟨k, hk, x, -, hx⟩ := alternatingCover_aux hτ hi isClosed_univ rfl h hS hcov.symm.subset
    fun x _ i hx hx' => disjoint_left.1 (hd i) hx hx'
  exact ⟨le_of_strictMono hk, k, hk, x, hx⟩

/-- (2.8): `F_n` implies `L_n`. -/
theorem AlternatingCover.noSmallCover (h : AlternatingCover τ n) : NoSmallCover τ n := by
  intro S hS hd hcov
  have := (h (n + 1) S hS hcov hd).1
  omega

/-- (2.6): `L_n` implies `C_n` in a normal space. -/
theorem NoSmallCover.closedSeveredBound [NormalSpace X] (hτ : Continuous τ) (hi : Involutive τ)
    (h : NoSmallCover τ n) : ClosedSeveredBound τ n := by
  intro r S hS hcov
  by_contra! hr
  have h1 (i : Fin r) : ∃ H U : Set X, IsClosed H ∧ IsOpen U ∧ S i = H ∪ τ ⁻¹' H ∧ H ⊆ U ∧
      Disjoint (closure U) (τ ⁻¹' closure U) := by
    obtain ⟨H, hH, hSH, hd⟩ := (isSevered_iff_of_isClosed (hS i).1).1 (hS i).2
    obtain ⟨V, W, hV, hW, hHV, hHW, hVW⟩ := normal_separation hH (hH.preimage hτ) hd
    obtain ⟨U, hU, hHU, hUV⟩ := normal_exists_closure_subset hH (hV.inter (hW.preimage hτ))
      fun x hx => ⟨hHV hx, hHW (by rwa [mem_preimage, hi])⟩
    exact ⟨H, U, hH, hU, hSH, hHU, disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 hVW (hUV hx').1 (hUV hx).2⟩
  choose H U hH hU hSH hHU hd using h1
  let Q : Set X := (⋃ i, τ ⁻¹' H i) \ ⋃ i, U i
  have hQ : IsClosed Q := (isClosed_iUnion_of_finite fun i => (hH i).preimage hτ).sdiff
    (isOpen_iUnion hU)
  have hQd : Disjoint Q (τ ⁻¹' Q) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx.1
    exact hx'.2 (mem_iUnion.2 ⟨i, hHU i hxi⟩)
  refine h (fun i => if hir : (i : ℕ) < r then closure (U ⟨i, hir⟩) else Q) (fun i => ?_)
    (fun i => ?_) (univ_subset_iff.1 fun x _ => ?_)
  · split_ifs
    exacts [isClosed_closure, hQ]
  · split_ifs
    exacts [hd _, hQd]
  · have hUx (i : Fin r) (hx : x ∈ U i) : x ∈ ⋃ i : Fin (n + 1),
        if hir : (i : ℕ) < r then closure (U ⟨i, hir⟩) else Q :=
      mem_iUnion.2 ⟨⟨i, by omega⟩, by simpa using subset_closure hx⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
    rw [hSH] at hxi
    rcases hxi with hxi | hxi
    · exact hUx i (hHU i hxi)
    · by_cases hxU : x ∈ ⋃ i, U i
      · obtain ⟨k, hxk⟩ := mem_iUnion.1 hxU
        exact hUx k hxk
      · exact mem_iUnion.2 ⟨⟨r, by omega⟩, by simpa using ⟨mem_iUnion.2 ⟨i, hxi⟩, hxU⟩⟩

/-! ### Closed sets that cover together with their translates -/

/-- (2.9): `Y_n` implies `P_n`. -/
theorem HasHalvings.alternatingHalfCover (hτ : Continuous τ) (hi : Involutive τ)
    (h : HasHalvings τ n univ) : AlternatingHalfCover τ n := by
  intro m S hS hd hcov
  suffices h1 : ∃ k : Fin (n + 1) → Fin m, StrictMono k ∧ ∃ x, ∀ i, τ^[i] x ∈ S (k i) by
    obtain ⟨k, hk, h1⟩ := h1
    exact ⟨le_of_strictMono hk, k, hk, h1⟩
  have hcov' : (⋃ i, S i) ∪ τ ⁻¹' (⋃ i, S i) = univ := by
    rw [preimage_iUnion, ← iUnion_union_distrib, hcov]
  cases n with
  | zero =>
    obtain ⟨x, -⟩ := h
    have key : ∀ y, y ∈ ⋃ i, S i →
        ∃ k : Fin 1 → Fin m, StrictMono k ∧ ∃ x, ∀ i, τ^[i] x ∈ S (k i) := fun y hy => by
      obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
      exact ⟨fun _ => i, Subsingleton.strictMono _, y, fun j => by
        simpa [Subsingleton.elim j 0] using hyi⟩
    exact (hcov'.symm.subset (mem_univ x)).elim (key x) (key (τ x))
  | succ n =>
    have hF : IsClosed (⋃ i, S i) := isClosed_iUnion_of_finite hS
    obtain ⟨hF1, hF2⟩ := isClosed_inter_preimage hτ hi hF
    obtain ⟨k, hk, x, -, hx⟩ := alternatingCover_aux hτ hi hF1 hF2 (h _ hF hcov') hS
      inter_subset_left fun x _ i hx hx' => disjoint_left.1 (hd i) hx hx'
    exact ⟨k, hk, x, hx⟩

/-- (2.10): `P_n` implies `R_n`. -/
theorem AlternatingHalfCover.alternatingPairs (hτ : Continuous τ) (hi : Involutive τ)
    (h : AlternatingHalfCover τ n) : AlternatingPairs τ n := by
  intro m S S' hS hS' hd hcov
  obtain ⟨hm, k, hk, x, hx⟩ := h m (fun i => S i ∩ τ ⁻¹' S' i)
    (fun i => (hS i).inter ((hS' i).preimage hτ))
    (fun i => disjoint_left.2 fun x hx hx' => disjoint_left.1 (hd i) hx'.1 hx.2)
    (univ_subset_iff.1 fun p _ => by
      obtain ⟨i, hp | hp⟩ := hcov p
      · exact mem_iUnion.2 ⟨i, .inl hp⟩
      · exact mem_iUnion.2 ⟨i, .inr ⟨hp.2, by rw [mem_preimage, hi]; exact hp.1⟩⟩)
  refine ⟨hm, k, hk, x, fun i => ⟨fun he => ?_, fun ho => ?_⟩⟩
  · have h1 := (hx i).1
    rwa [iterate_even hi he] at h1
  · have h1 := (hx i).2
    rwa [iterate_odd hi ho, mem_preimage, hi] at h1

/-- (2.11): `R_n` implies `P_n`. -/
theorem AlternatingPairs.alternatingHalfCover (hτ : Continuous τ) (hi : Involutive τ)
    (h : AlternatingPairs τ n) : AlternatingHalfCover τ n := by
  intro m S hS hd hcov
  obtain ⟨hm, k, hk, x, hx⟩ := h m S (fun i => τ ⁻¹' S i) hS (fun i => (hS i).preimage hτ) hd
    fun p => by
      obtain ⟨i, hp⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ p))
      exact ⟨i, hp.imp (fun hp => ⟨hp, by rwa [mem_preimage, hi]⟩) fun hp => ⟨hp, hp⟩⟩
  refine ⟨hm, k, hk, x, fun i => ?_⟩
  rcases Nat.even_or_odd (i : ℕ) with he | ho
  · rw [iterate_even hi he]
    exact (hx i).1 he
  · rw [iterate_odd hi ho]
    exact (hx i).2 ho

/-- (2.12): `P_n` implies `V_n`. -/
theorem AlternatingHalfCover.halfCoverPoint (hτ : Continuous τ) (hi : Involutive τ)
    (h : AlternatingHalfCover τ n) : HalfCoverPoint τ n := by
  intro S hS hd hcov
  have hit (i : ℕ) (x : X) : τ^[i] (τ^[i] x) = x := by
    rw [← iterate_add_apply, iterate_even hi ⟨i, rfl⟩]
  have hcomm (i : ℕ) (x : X) : τ^[i] (τ x) = τ (τ^[i] x) := by
    rw [← iterate_succ_apply, iterate_succ_apply']
  obtain ⟨-, k, hk, x, hx⟩ := h (n + 1) (fun i => τ^[i] ⁻¹' S i)
    (fun i => (hS i).preimage (hτ.iterate _))
    (fun i => disjoint_left.2 fun x hx hx' => disjoint_left.1 (hd i) hx (by
      rwa [mem_preimage, ← hcomm]))
    (univ_subset_iff.1 fun p _ => by
      obtain ⟨i, hp⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ p))
      refine mem_iUnion.2 ⟨i, ?_⟩
      rcases Nat.even_or_odd (i : ℕ) with he | ho
      · simpa [iterate_even hi he] using hp
      · simpa [iterate_odd hi ho, hi p] using hp.symm)
  have hkid : k = id := funext fun i => le_antisymm hk.apply_le hk.le_apply
  refine ⟨x, mem_iInter.2 fun i => ?_⟩
  have h1 := hx i
  rwa [hkid, id, mem_preimage, hit] at h1

/-- (2.13): `V_n` implies `T_n`. -/
theorem HalfCoverPoint.signedCoverPoint (hτ : Continuous τ) (hi : Involutive τ)
    (h : HalfCoverPoint τ n) : SignedCoverPoint τ n := by
  intro S S' hS hS' hd hd' hdS hcov
  let B : Fin (n + 1) → Set X := fun i => S i ∪ τ ⁻¹' S' i ∩ ⋃ j ∈ Iio i, S' j
  obtain ⟨x, hx⟩ := h B (fun i => (hS i).union (((hS' i).preimage hτ).inter
      ((toFinite (Iio i)).isClosed_biUnion fun j _ => hS' j)))
    (fun i => disjoint_left.2 fun x hx hx' => by
      have h1 : x ∈ S i → x ∉ S' i := fun h => disjoint_left.1 (hdS i) h
      have h2 : τ x ∈ S i → τ x ∉ S' i := fun h => disjoint_left.1 (hdS i) h
      have h3 : x ∈ S i → τ x ∉ S i := fun h => disjoint_left.1 (hd i) h
      have h4 : x ∈ S' i → τ x ∉ S' i := fun h => disjoint_left.1 (hd' i) h
      simp only [B, mem_union, mem_inter_iff, mem_preimage, hi x] at hx hx'
      tauto)
    (univ_subset_iff.1 fun x _ => by
      obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
      obtain ⟨k, hxk⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ (τ x)))
      rcases hxi with hxi | hxi
      · exact mem_iUnion.2 ⟨i, .inl (.inl hxi)⟩
      rcases hxk with hxk | hxk
      · exact mem_iUnion.2 ⟨k, .inr (.inl hxk)⟩
      have hik : i ≠ k := fun h => disjoint_left.1 (hd' i) hxi (h ▸ hxk)
      rcases hik.lt_or_gt with h | h
      · exact mem_iUnion.2 ⟨k, .inl (.inr ⟨hxk, mem_iUnion₂.2 ⟨i, h, hxi⟩⟩)⟩
      · exact mem_iUnion.2 ⟨i, .inr (.inr ⟨by rwa [mem_preimage, hi],
          mem_iUnion₂.2 ⟨k, h, hxk⟩⟩)⟩)
  refine ⟨x, mem_iInter.2 fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine (mem_iInter.1 hx i).resolve_right ?_
    rintro ⟨-, h1⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h1
    exact disjoint_left.1 (hdS j) (ih j hj) hxj

/-- (2.14): `T_n` implies `V_n`. -/
theorem SignedCoverPoint.halfCoverPoint (hτ : Continuous τ) (hi : Involutive τ)
    (h : SignedCoverPoint τ n) : HalfCoverPoint τ n := fun S hS hd hcov =>
  h S (fun i => τ ⁻¹' S i) hS (fun i => (hS i).preimage hτ) hd
    (fun i => disjoint_left.2 fun x hx hx' => disjoint_left.1 (hd i)
      (show x ∈ S i by rwa [mem_preimage, mem_preimage, hi] at hx') hx) hd hcov

/-- (2.15): `V_n` implies `C_n`. -/
theorem HalfCoverPoint.closedSeveredBound (h : HalfCoverPoint τ n) : ClosedSeveredBound τ n := by
  intro r S hS hcov
  by_contra! hr
  choose H hH hSH hd using fun i => (isSevered_iff_of_isClosed (hS i).1).1 (hS i).2
  obtain ⟨x, hx⟩ := h (fun i => if hir : (i : ℕ) < r then H ⟨i, hir⟩ else ∅) (fun i => by
      split_ifs
      exacts [hH _, isClosed_empty]) (fun i => by
      split_ifs
      exacts [hd _, disjoint_bot_left])
    (univ_subset_iff.1 fun x _ => by
      obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
      rw [hSH] at hxi
      exact mem_iUnion.2 ⟨⟨i, by omega⟩, by simpa using hxi⟩)
  simpa using mem_iInter.1 hx ⟨r, by omega⟩

/-- (2.16): `P_n` implies `H_n`. -/
theorem AlternatingHalfCover.closedSeveredIntersection (hi : Involutive τ)
    (h : AlternatingHalfCover τ n) : ClosedSeveredIntersection τ n := by
  classical
  intro 𝒮 h𝒮 hcov
  choose H hH hSH hd using fun S : 𝒮 => (isSevered_iff_of_isClosed (h𝒮 S S.2).1).1 (h𝒮 S S.2).2
  let e := 𝒮.equivFin.symm
  obtain ⟨-, k, hk, x, hx⟩ := h 𝒮.card (fun i => H (e i)) (fun i => hH _) (fun i => hd _)
    (univ_subset_iff.1 fun x _ => by
      obtain ⟨S, hS, hxS⟩ := hcov.symm.subset (mem_univ x)
      refine mem_iUnion.2 ⟨𝒮.equivFin ⟨S, hS⟩, ?_⟩
      rw [← hSH, show e (𝒮.equivFin ⟨S, hS⟩) = ⟨S, hS⟩ from Equiv.symm_apply_apply _ _]
      exact hxS)
  refine ⟨Finset.univ.image fun i => (e (k i)).1, fun S hS => ?_, ?_, x, fun S hS => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hS
    exact (e (k i)).2
  · have hinj : Injective fun i => (e (k i)).1 :=
      Subtype.val_injective.comp (e.injective.comp hk.injective)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
    have h1 : τ^[i] x ∈ (e (k i)).1 := by
      rw [hSH]
      exact .inl (hx i)
    have h2 := (h𝒮 _ (e (k i)).2).2.preimage_eq hi
    rcases Nat.even_or_odd (i : ℕ) with he | ho
    · rwa [iterate_even hi he] at h1
    · rwa [iterate_odd hi ho, ← mem_preimage, h2] at h1

/-! ### Maps -/

/-- (2.19): `O_n` implies `Z_n`. -/
theorem OpenSeveredBound.noMapToSphere (hτ : Continuous τ) (hi : Involutive τ)
    (h : OpenSeveredBound τ n) : NoMapToSphere τ n := by
  cases n with
  | zero =>
    by_contra h1
    have := not_nonempty_iff.1 h1
    exact absurd (h 0 Fin.elim0 (fun i => i.elim0) (Subsingleton.elim _ _)) (by omega)
  | succ n =>
    rintro ⟨f, hf, hodd⟩
    have hc (i : Fin (n + 1)) : Continuous fun x => f x i := by fun_prop
    have h1 (i : Fin (n + 1)) : IsOpen {x | f x i ≠ 0} := isOpen_ne_fun (hc i) continuous_const
    refine absurd (h (n + 1) (fun i => {x | f x i ≠ 0}) (fun i => ⟨h1 i, ?_⟩)
      (univ_subset_iff.1 fun x _ => ?_)) (by omega)
    · refine (isSevered_iff_of_isOpen hτ hi (h1 i)).2
        ⟨{x | 0 < f x i}, isOpen_lt continuous_const (hc i), ?_, ?_⟩
      · ext x
        simp [hodd, lt_or_lt_iff_ne, eq_comm]
      · refine disjoint_left.2 fun x hx hx' => ?_
        simp only [mem_ofPred_eq, mem_preimage, hodd, PiLp.neg_apply] at hx hx'
        linarith
    · by_contra hx
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hx
      have h2 : f x = 0 := PiLp.ext hx
      have h3 := hf x
      rw [h2, norm_zero] at h3
      exact zero_ne_one h3

/-- (2.20): `Z_n` implies `E_n`. -/
theorem NoMapToSphere.oddMapsVanish (h : NoMapToSphere τ n) : OddMapsVanish τ n := by
  intro f hf hodd
  cases n with
  | zero =>
    obtain ⟨x⟩ := h
    exact ⟨x, Subsingleton.elim _ _⟩
  | succ n =>
    by_contra! h1
    exact h (indexLE_of_nonzero ⟨f, hf⟩ h1 hodd)

/-- (2.21): `E_n` implies `B_n`. -/
theorem OddMapsVanish.antipodesIdentified (hτ : Continuous τ) (hi : Involutive τ)
    (h : OddMapsVanish τ n) : AntipodesIdentified τ n := by
  intro f hf
  obtain ⟨x, hx⟩ := h (fun x => f x - f (τ x)) (hf.sub (hf.comp hτ)) fun x => by simp [hi x]
  exact ⟨x, sub_eq_zero.1 hx⟩

/-- (2.22): `B_n` implies `C_n` in a normal space. -/
theorem AntipodesIdentified.closedSeveredBound [NormalSpace X] (hτ : Continuous τ)
    (hi : Involutive τ) (h : AntipodesIdentified τ n) : ClosedSeveredBound τ n := by
  intro r S hS hcov
  by_contra! hr
  choose H hH hSH hd using fun i => (isSevered_iff_of_isClosed (hS i).1).1 (hS i).2
  choose f hf0 hf1 _ using fun i =>
    exists_continuous_zero_one_of_isClosed (hH i) ((hH i).preimage hτ) (hd i)
  obtain ⟨x, hx⟩ := h
    (fun x => WithLp.toLp 2 fun i => if hir : (i : ℕ) < r then f ⟨i, hir⟩ x else 0) (by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      split_ifs
      exacts [(f _).continuous, continuous_const])
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ x))
  have h1 : f i x = f i (τ x) := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨i, by omega⟩) hx
    simpa using h2
  rw [hSH] at hxi
  rcases hxi with hxi | hxi
  · have h2 : τ x ∈ τ ⁻¹' H i := by rwa [mem_preimage, hi]
    rw [hf0 i hxi, hf1 i h2] at h1
    exact zero_ne_one h1
  · rw [hf1 i hxi, hf0 i hxi] at h1
    exact one_ne_zero h1

/-! ### The equivalence -/

/-- **Equivalent formulations of the Borsuk–Ulam theorem** (P. Bacon, *Equivalent formulations of
the Borsuk–Ulam theorem*, Canad. J. Math. 18 (1966), 492–502, (2.23)): for a normal space `X` with a
continuous involution `τ`, which may have fixed points, and for `n ≥ 0`, the fifteen properties of
covers by severed sets, of covers by closed sets without antipodal pairs and of maps to Euclidean
spaces and spheres are equivalent. -/
theorem tfae [NormalSpace X] (hτ : Continuous τ) (hi : Involutive τ) (n : ℕ) :
    List.TFAE [ClosedSeveredBound τ n, OpenSeveredBound τ n, HasHalvings τ n univ,
      ComplementaryPoint τ n, NoSmallCover τ n, AlternatingCover τ n, AlternatingHalfCover τ n,
      AlternatingPairs τ n, HalfCoverPoint τ n, SignedCoverPoint τ n,
      ClosedSeveredIntersection τ n, OpenSeveredIntersection τ n, NoMapToSphere τ n,
      OddMapsVanish τ n, AntipodesIdentified τ n] := by
  tfae_have 1 → 2 := fun h => h.openSeveredBound hτ hi
  tfae_have 2 → 3 := fun h => h.hasHalvings hτ hi
  tfae_have 3 → 4 := fun h => h.complementaryPoint hτ hi
  tfae_have 4 → 5 := fun h => h.noSmallCover
  tfae_have 5 → 1 := fun h => h.closedSeveredBound hτ hi
  tfae_have 3 → 6 := fun h => h.alternatingCover hτ hi
  tfae_have 6 → 5 := fun h => h.noSmallCover
  tfae_have 3 → 7 := fun h => h.alternatingHalfCover hτ hi
  tfae_have 7 → 8 := fun h => h.alternatingPairs hτ hi
  tfae_have 8 → 7 := fun h => h.alternatingHalfCover hτ hi
  tfae_have 7 → 9 := fun h => h.halfCoverPoint hτ hi
  tfae_have 9 → 10 := fun h => h.signedCoverPoint hτ hi
  tfae_have 10 → 9 := fun h => h.halfCoverPoint hτ hi
  tfae_have 9 → 1 := fun h => h.closedSeveredBound
  tfae_have 7 → 11 := fun h => h.closedSeveredIntersection hi
  tfae_have 11 → 12 := fun h => h.openSeveredIntersection hτ hi
  tfae_have 12 → 2 := fun h => h.openSeveredBound
  tfae_have 2 → 13 := fun h => h.noMapToSphere hτ hi
  tfae_have 13 → 14 := fun h => h.oddMapsVanish
  tfae_have 14 → 15 := fun h => h.antipodesIdentified hτ hi
  tfae_have 15 → 1 := fun h => h.closedSeveredBound hτ hi
  tfae_finish

/-! ### Spaces with an equivariant map from a sphere -/

/-- If there is an equivariant map from the sphere `S^n` to `X`, then every continuous map
`X → ℝ^n` identifies the two points of an antipodal pair. For the sphere itself this is the theorem
of Borsuk and Ulam. -/
theorem antipodesIdentified_of_map {f : Examples.Sphere n → X} (hf : Continuous f)
    (hfτ : ∀ x, f (-x) = τ (f x)) : AntipodesIdentified τ n := by
  intro g hg
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq_euclidean le_rfl (hg.comp hf)
  exact ⟨f x, by rw [← hfτ]; exact hx⟩

/-- **Severed covers of the sphere**: the sphere `S^n` is not covered by fewer than `n + 1` closed
sets that are severed for the antipodal map. -/
theorem closedSeveredBound_sphere (n : ℕ) :
    ClosedSeveredBound (fun x : Examples.Sphere n => -x) n :=
  (antipodesIdentified_of_map continuous_id fun _ => rfl).closedSeveredBound continuous_neg
    neg_involutive

end TopComb.InvolutionCovers
