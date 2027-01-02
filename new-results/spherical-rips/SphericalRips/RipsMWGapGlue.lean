import SphericalRips.RipsMWGapLab

/-!
# Gap criterion, III: descent on the pieces and the gluing induction

The descent deformation of `RipsMWDescent` on `DiamLe n k t` (`k = |S|`) acts on the labels of
`S` of a piece `Piece n N t S`, leaving the other positions and all weights fixed (`pieceDeform`). Hence the inclusions of the pieces and of
their zero-weight strata are homotopy equivalences (`isHomotopyEquivOn_piece`), and the library
gluing lemma for closed pieces, applied along the support filtration, gives the homotopy
equivalence `Lab n N a ≃ Lab n N t` (`exists_homotopyEquiv_lab`).
-/

noncomputable section

open Real Set TauCeti unitInterval TopComb
open scoped RealInnerProductSpace

namespace SphericalRips.MWGap

variable {n N : ℕ}

/-! ## Deformations give homotopy equivalences on restrictions -/

/-- A deformation of `B` into `A ⊆ B` keeping `A` in `A` and `Z` in `Z` makes both inclusions
`A ⊆ B` and `A ∩ Z ⊆ B ∩ Z` homotopy equivalences. -/
theorem isHomotopyEquivOn_of_deformation {X : Type*} [TopologicalSpace X] {A B Z : Set X}
    (hAB : A ⊆ B) (G : C(I × B, B)) (h0 : ∀ x, G (0, x) = x) (h1 : ∀ x, (G (1, x)).1 ∈ A)
    (hA : ∀ s (x : B), x.1 ∈ A → (G (s, x)).1 ∈ A)
    (hZ : ∀ s (x : B), x.1 ∈ Z → (G (s, x)).1 ∈ Z) :
    IsHomotopyEquivOn (ContinuousMap.id X) A B ∧
      IsHomotopyEquivOn (ContinuousMap.id X) (A ∩ Z) (B ∩ Z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, -⟩ := exists_homotopyEquiv_of_deformation hAB G h0 h1 hA
    exact ⟨e, he⟩
  · let G' : C(I × ↥(B ∩ Z), ↥(B ∩ Z)) :=
      ⟨fun p => ⟨(G (p.1, ⟨p.2.1, p.2.2.1⟩)).1, (G _).2, hZ _ _ p.2.2.2⟩,
        ((continuous_subtype_val.comp (G.continuous.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp continuous_snd).subtype_mk _))))).subtype_mk _⟩
    obtain ⟨e, he, -⟩ := exists_homotopyEquiv_of_deformation (inter_subset_inter_left Z hAB) G'
      (fun x => Subtype.ext (by have := congrArg Subtype.val (h0 ⟨x.1, x.2.1⟩); exact this))
      (fun x => ⟨h1 _, hZ _ _ x.2.2⟩)
      (fun s x hx => ⟨hA s ⟨x.1, x.2.1⟩ hx.1, hZ _ _ x.2.2⟩)
    exact ⟨e, he⟩

/-! ## The descent deformation on a piece -/

section Descent

variable {S : Finset (Fin N)}

/-- The positions of the labels of `S`, relabeled by `Fin |S|`. -/
def restr (S : Finset (Fin N)) (x : Fin N → Eu (n + 1)) : Fin S.card → Eu (n + 1) :=
  fun m => x (S.equivFin.symm m)

/-- Replace the positions of the labels of `S` by `y`. -/
def extend (S : Finset (Fin N)) (x : Fin N → Eu (n + 1)) (y : Fin S.card → Eu (n + 1)) :
    Fin N → Eu (n + 1) :=
  fun i => if h : i ∈ S then y (S.equivFin ⟨i, h⟩) else x i

theorem extend_restr (x : Fin N → Eu (n + 1)) : extend S x (restr S x) = x := by
  funext i
  by_cases h : i ∈ S <;> simp [extend, restr, h]

theorem restr_extend (x : Fin N → Eu (n + 1)) (y : Fin S.card → Eu (n + 1)) :
    restr S (extend S x y) = y := by
  funext m
  simp [extend, restr]

theorem continuous_extend :
    Continuous fun p : (Fin N → Eu (n + 1)) × (Fin S.card → Eu (n + 1)) =>
      extend S p.1 p.2 := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ S
  · simp only [extend, h, ↓reduceDIte]; fun_prop
  · simp only [extend, h, ↓reduceDIte]; fun_prop

theorem restr_mem {t : ℝ} {q : Amb n N} (hq : q ∈ Piece n N t S) :
    restr S q.1 ∈ DiamLe n S.card t := by
  refine ⟨fun m => hq.1 _, fun m m' hmm' => ?_⟩
  rw [neg_neg]
  exact hq.2.2.2 _ (S.equivFin.symm m).2 _ (S.equivFin.symm m').2
    fun h => hmm' (S.equivFin.symm.injective (Subtype.ext h))

theorem extend_mem {t c : ℝ} {q : Amb n N} (hq : q ∈ Piece n N t S)
    {y : Fin S.card → Eu (n + 1)} (hy : y ∈ DiamLe n S.card c) :
    (extend S q.1 y, q.2) ∈ Piece n N c S := by
  refine ⟨fun i => ?_, hq.2.1, hq.2.2.1, fun i hi j hj hij => ?_⟩
  · by_cases h : i ∈ S
    · simp only [extend, h, ↓reduceDIte]; exact hy.1 _
    · simp only [extend, h, ↓reduceDIte]; exact hq.1 i
  · simp only [extend, hi, hj, ↓reduceDIte]
    have := hy.2 (S.equivFin ⟨i, hi⟩) (S.equivFin ⟨j, hj⟩)
      fun h => hij (congrArg Subtype.val (S.equivFin.injective h))
    rwa [neg_neg] at this

/-- The descent deformation of `RipsMWDescent` acting on the labels of `S`. -/
def pieceDeform {t : ℝ} (H : C(I × DiamLe n S.card t, DiamLe n S.card t))
    (p : I × Piece n N t S) : Piece n N t S :=
  ⟨(extend S p.2.1.1 (H (p.1, ⟨restr S p.2.1.1, restr_mem p.2.2⟩)).1, p.2.1.2),
    extend_mem p.2.2 (H _).2⟩

theorem continuous_pieceDeform {t : ℝ} (H : C(I × DiamLe n S.card t, DiamLe n S.card t)) :
    Continuous (pieceDeform (N := N) H) := by
  have hr : Continuous fun q : Piece n N t S => restr S q.1.1 :=
    continuous_pi fun m => (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
  have hy : Continuous fun p : I × Piece n N t S =>
      (H (p.1, ⟨restr S p.2.1.1, restr_mem p.2.2⟩)).1 :=
    continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk ((hr.comp continuous_snd).subtype_mk _)))
  have hx : Continuous fun p : I × Piece n N t S => p.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hw : Continuous fun p : I × Piece n N t S => p.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_extend.comp (hx.prodMk hy)).prodMk hw).subtype_mk _

/-- **Descent on a piece.** If `H` is a descent deformation of `DiamLe n |S| t` into
`DiamLe n |S| a`, the inclusions `Piece a S ⊆ Piece t S` and `Bdry a S ⊆ Bdry t S` are homotopy
equivalences. -/
theorem isHomotopyEquivOn_piece {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ π)
    {H : C(I × DiamLe n S.card t, DiamLe n S.card t)} (hH : IsDescentDeformation n S.card a t H) :
    IsHomotopyEquivOn (ContinuousMap.id (Amb n N)) (Piece n N a S) (Piece n N t S) ∧
      IsHomotopyEquivOn (ContinuousMap.id (Amb n N)) (Bdry n N a S) (Bdry n N t S) := by
  refine isHomotopyEquivOn_of_deformation (Z := ZeroOn S) (piece_mono ha hat ht S)
    ⟨pieceDeform H, continuous_pieceDeform H⟩ (fun q => ?_) (fun q => ?_) (fun s q hq => ?_)
    (fun s q hq => hq)
  · apply Subtype.ext
    change (extend S q.1.1 (H (0, ⟨restr S q.1.1, restr_mem q.2⟩)).1, q.1.2) = q.1
    rw [hH.zero, extend_restr]
  · exact extend_mem q.2 (hH.one _)
  · exact extend_mem q.2 (hH.mem_diamLe s _ (restr_mem hq))

end Descent

/-! ## The gluing induction -/

section Glue

/-- The union of no pieces is empty; the inclusion of empty sets is a homotopy equivalence. -/
theorem isHomotopyEquivOn_empty {X : Type*} [TopologicalSpace X] (f : C(X, X)) :
    IsHomotopyEquivOn f (∅ : Set X) ∅ :=
  ⟨(Homeomorph.empty (X := (∅ : Set X)) (Y := (∅ : Set X))).toHomotopyEquiv,
    fun x => x.2.elim⟩

/-- Inside a downward closed family, a piece of maximal support meets the union of the other
pieces in its zero-weight stratum. -/
theorem piece_inter_uPiece {t : ℝ} {F : Finset (Finset (Fin N))}
    (hF : ∀ S ∈ F, ∀ T ⊆ S, T ∈ F) {S : Finset (Fin N)} (hS : S ∈ F)
    (hmax : ∀ T ∈ F, T.card ≤ S.card) :
    Piece n N t S ∩ UPiece n N t (F.erase S) = Bdry n N t S := by
  ext q
  simp only [UPiece, mem_inter_iff, mem_iUnion, Finset.mem_erase, exists_prop, Bdry, ZeroOn,
    mem_ofPred_eq]
  constructor
  · rintro ⟨hq, T, ⟨hTS, hT⟩, hqT⟩
    refine ⟨hq, ?_⟩
    by_contra hc
    push Not at hc
    have hST : S ⊆ T := fun i hi => by
      by_contra hiT
      exact hc i hi (hqT.2.2.1 i hiT)
    exact hTS (Finset.eq_of_subset_of_card_le hST (hmax T hT)).symm
  · rintro ⟨hq, i, hi, hqi⟩
    refine ⟨hq, S.erase i, ⟨fun h => ?_, hF S hS _ (Finset.erase_subset i S)⟩, hq.1, hq.2.1,
      fun j hj => ?_, fun j hj k hk hjk => hq.2.2.2 j (Finset.mem_of_mem_erase hj) k
        (Finset.mem_of_mem_erase hk) hjk⟩
    · exact Finset.notMem_erase i S (by rw [h]; exact hi)
    · by_cases hji : j = i
      · exact hji ▸ hqi
      · exact hq.2.2.1 j fun hjS => hj (Finset.mem_erase.2 ⟨hji, hjS⟩)

/-- **The gluing induction** along the support filtration of a downward closed family of
supports. -/
theorem isHomotopyEquivOn_uPiece {a t : ℝ}
    (hpc : ∀ S : Finset (Fin N),
      IsHomotopyEquivOn (ContinuousMap.id (Amb n N)) (Piece n N a S) (Piece n N t S) ∧
        IsHomotopyEquivOn (ContinuousMap.id (Amb n N)) (Bdry n N a S) (Bdry n N t S))
    (F : Finset (Finset (Fin N))) (hF : ∀ S ∈ F, ∀ T ⊆ S, T ∈ F) :
    IsHomotopyEquivOn (ContinuousMap.id (Amb n N)) (UPiece n N a F) (UPiece n N t F) := by
  induction F using Finset.strongInduction with
  | H F ih =>
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have h : ∀ c, UPiece n N c ∅ = ∅ := fun c => by simp [UPiece]
    rw [h, h]
    exact isHomotopyEquivOn_empty _
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card hne
  have hF' : ∀ T ∈ F.erase S, ∀ T' ⊆ T, T' ∈ F.erase S := by
    intro T hT T' hT'
    obtain ⟨hTS, hTF⟩ := Finset.mem_erase.1 hT
    refine Finset.mem_erase.2 ⟨fun h => hTS ?_, hF T hTF T' hT'⟩
    subst h
    exact (Finset.eq_of_subset_of_card_le hT' (hmax T hTF)).symm
  have hU : ∀ c, UPiece n N c F = Piece n N c S ∪ UPiece n N c (F.erase S) := fun c => by
    conv_lhs => rw [← Finset.insert_erase hS]
    simp only [UPiece, Finset.set_biUnion_insert]
  have hval : ∀ c, (Subtype.val ⁻¹' UPiece n N c (F.erase S) : Set (Piece n N c S)) =
      Subtype.val ⁻¹' ZeroOn S := fun c => by
    ext q
    have h := Set.ext_iff.1 (piece_inter_uPiece (t := c) hF hS hmax) q.1
    simp only [mem_inter_iff, Bdry] at h
    exact ⟨fun h1 => (h.1 ⟨q.2, h1⟩).2, fun h2 => (h.2 ⟨q.2, h2⟩).2⟩
  have hhep : ∀ c, HasHomotopyExtensionProperty
      (Subtype.val ⁻¹' UPiece n N c (F.erase S) : Set (Piece n N c S)) := fun c => by
    rw [hval c]
    exact (ndrBdry n c S).hasHomotopyExtensionProperty
  rw [hU a, hU t]
  refine IsHomotopyEquivOn.union (isClosed_piece a S) (isClosed_uPiece a _) (isClosed_piece t S)
    (isClosed_uPiece t _) (hhep a) (hhep t) (hpc S).1
    (ih _ (Finset.erase_ssubset hS) hF') ?_
  rw [piece_inter_uPiece hF hS hmax, piece_inter_uPiece hF hS hmax]
  exact (hpc S).2

/-- **The labeled law spaces at two levels are homotopy equivalent**: if
`0 < a ≤ t < π` and no `k`-label stationary value with `k ≤ N` lies in `[a, t]`, the inclusion
`Lab n N a ⊆ Lab n N t` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_lab {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t < π)
    (hst : ∀ k ≤ N, ∀ D, a ≤ D → D ≤ t → ¬ StationaryN n k D) :
    ∃ e : ContinuousMap.HomotopyEquiv (Lab n N a) (Lab n N t), ∀ q, (e q : Amb n N) = q := by
  have hpc : ∀ S : Finset (Fin N),
      IsHomotopyEquivOn (ContinuousMap.id (Amb n N)) (Piece n N a S) (Piece n N t S) ∧
        IsHomotopyEquivOn (ContinuousMap.id (Amb n N)) (Bdry n N a S) (Bdry n N t S) := by
    intro S
    have hk : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
    obtain ⟨H, hH⟩ := exists_descentDeformation ha hat ht (hst S.card hk)
    exact isHomotopyEquivOn_piece ha.le hat ht.le hH
  obtain ⟨e, he⟩ := isHomotopyEquivOn_uPiece hpc Finset.univ fun _ _ _ _ => Finset.mem_univ _
  exact ⟨e, he⟩

end Glue

end SphericalRips.MWGap
