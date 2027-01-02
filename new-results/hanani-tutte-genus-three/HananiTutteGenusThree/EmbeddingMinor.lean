import HananiTutteGenusThree.EmbeddingSurface
import HananiTutteGenusThree.EmbeddingRibbon

/-!
# Rotation minors: from a host rotation to a rotation of a minor

Milestone M4 of the proof of `EmbeddingRotationPrinciple`. A host rotation state `S₀` (for
example the 1-skeleton of an oriented triangulated surface, `surfaceState`), with all darts
active, a vertex labelling `t` of its darts and `Bound S₀ B`, is reduced by a list of steps,
each of which deletes or contracts an edge (`run`). A step is allowed if the edge is still
present and is not a loop for the current vertex labelling (`Valid`); contracting an edge merges
the labels of its ends (`mergeCol`).

**Theorem** (`minor_rotation`). If after the steps the remaining darts are the darts of a finite
loopless multigraph `G` (through an injection `ι`, compatible with the reversals), and the final
labels of the remaining darts are the vertices of `G` (through an injection `ρ`), then `G` has a
rotation `next` (`IsRotation`) with `2c - B ≤ |V| - |E| + #faces` for every colouring of the
vertices of `G` by `c` colours that is constant along edges and uses every colour.

The invariant (`Inv`) says that the labels are constant along the rotation, that darts of one
label lie in one cycle of the rotation, and which darts are present. The bound is carried along
by `RotState.Bound.delete` and `RotState.Bound.contract`; merging uses that the transposition of
two darts of different cycles merges the two cycles (`sameCycle_mul_swap`,
`sameCycle_mul_swap_of_sameCycle`).
-/

namespace HananiTutteGenusThree.Embedding

open Equiv Equiv.Perm HananiTutteGenusThree.RotationMinor

set_option linter.unusedSectionVars false

variable {H : Type} [Fintype H] [DecidableEq H]

/-! ### Merging two cycles -/

section Merge

variable {σ : Perm H} {a b : H}

theorem sameCycle_mul_swap_apply (hloop : ¬σ.SameCycle a b) :
    (σ * swap a b).SameCycle (σ b) b := by
  classical
  have hex : ∃ n : ℕ, (σ ^ n) (σ b) = b :=
    (sameCycle_apply_left.2 (SameCycle.refl σ b)).exists_nat_pow_eq
  let m := Nat.find hex
  have hm : (σ ^ m) (σ b) = b := Nat.find_spec hex
  have hmin : ∀ j < m, (σ ^ j) (σ b) ≠ b := fun j hj => Nat.find_min hex hj
  have hna : ∀ j : ℕ, (σ ^ j) (σ b) ≠ a := by
    intro j hj
    apply hloop
    refine SameCycle.symm ⟨((j + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ, Perm.mul_apply, hj]
  have hpow : ∀ j ≤ m, ((σ * swap a b) ^ j) (σ b) = (σ ^ j) (σ b) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e1 : ((σ * swap a b) ^ (j + 1)) (σ b) =
          (σ * swap a b) (((σ * swap a b) ^ j) (σ b)) := by rw [pow_succ', Perm.mul_apply]
      have e2 : (σ ^ (j + 1)) (σ b) = σ ((σ ^ j) (σ b)) := by rw [pow_succ', Perm.mul_apply]
      rw [e1, e2, ih (by omega), Perm.mul_apply,
        swap_apply_of_ne_of_ne (hna j) (hmin j (by omega))]
  exact ⟨m, by rw [zpow_natCast, hpow m le_rfl, hm]⟩

/-- The transposition of two darts of different cycles merges the two cycles. -/
theorem sameCycle_mul_swap (hloop : ¬σ.SameCycle a b) : (σ * swap a b).SameCycle a b := by
  have h := sameCycle_mul_swap_apply hloop
  have ha : (σ * swap a b) a = σ b := by simp [Perm.mul_apply]
  have h1 : (σ * swap a b).SameCycle a (σ b) := by
    rw [← ha]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  exact h1.trans h

/-- Merging two cycles does not split any cycle. -/
theorem sameCycle_mul_swap_of_sameCycle (hloop : ¬σ.SameCycle a b) {x y : H}
    (h : σ.SameCycle x y) : (σ * swap a b).SameCycle x y := by
  have hstep : ∀ z, (σ * swap a b).SameCycle z (σ z) := by
    intro z
    by_cases hza : z = a
    · rw [hza]
      have hb : (σ * swap a b) b = σ a := by simp [Perm.mul_apply]
      rw [← hb]
      exact (sameCycle_mul_swap hloop).trans (sameCycle_apply_right.2 (SameCycle.refl _ _))
    by_cases hzb : z = b
    · rw [hzb]
      have ha : (σ * swap a b) a = σ b := by simp [Perm.mul_apply]
      rw [← ha]
      exact (sameCycle_mul_swap hloop).symm.trans (sameCycle_apply_right.2 (SameCycle.refl _ _))
    · have : (σ * swap a b) z = σ z := by
        simp [Perm.mul_apply, swap_apply_of_ne_of_ne hza hzb]
      rw [← this]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rw [pow_zero, one_apply]
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hstep _)

end Merge

/-! ### The invariant of a reduction -/

variable {W : Type} [DecidableEq W]

/-- Merge the label of `b` into the label of `a`. -/
def mergeCol (γ : H → W) (a b : H) : H → W := fun d => if γ d = γ b then γ a else γ d

/-- The invariant: `γ` labels the vertices of `S`, and the present darts are `A`, with the host
reversal `α₀`. -/
structure Inv (α₀ : Perm H) (S : RotState H) (γ : H → W) (A : Finset H) : Prop where
  wf : S.WF
  col : ∀ d, γ (S.σ d) = γ d
  same : ∀ x y, S.α x ≠ x → S.α y ≠ y → γ x = γ y → S.σ.SameCycle x y
  act : ∀ d, S.α d ≠ d ↔ d ∈ A
  rev : ∀ d ∈ A, S.α d = α₀ d

/-- One step: delete (`false`) or contract (`true`) the edge of a dart. -/
def stepRun (α₀ : Perm H) (S : RotState H) (γ : H → W) (A : Finset H) (s : Bool × H) :
    RotState H × (H → W) × Finset H :=
  (if s.1 then S.contract s.2 (α₀ s.2) else S.delete s.2 (α₀ s.2),
    if s.1 then mergeCol γ s.2 (α₀ s.2) else γ, A \ {s.2, α₀ s.2})

/-- A list of steps. -/
def run (α₀ : Perm H) : RotState H → (H → W) → Finset H → List (Bool × H) →
    RotState H × (H → W) × Finset H
  | S, γ, A, [] => (S, γ, A)
  | S, γ, A, s :: L =>
    run α₀ (stepRun α₀ S γ A s).1 (stepRun α₀ S γ A s).2.1 (stepRun α₀ S γ A s).2.2 L

/-- The steps are allowed: each edge is present and is not a loop for the current labels. -/
def Valid (α₀ : Perm H) : (H → W) → Finset H → List (Bool × H) → Prop
  | _, _, [] => True
  | γ, A, s :: L => s.2 ∈ A ∧ γ s.2 ≠ γ (α₀ s.2) ∧
      Valid α₀ (if s.1 then mergeCol γ s.2 (α₀ s.2) else γ) (A \ {s.2, α₀ s.2}) L

section Step

variable {α₀ : Perm H} {S : RotState H} {γ : H → W} {A : Finset H}

theorem Inv.not_sameCycle (hI : Inv α₀ S γ A) {a b : H} (hne : γ a ≠ γ b) :
    ¬S.σ.SameCycle a b :=
  fun h => hne (invariant_cycle _ γ hI.col h)

theorem mergeCol_of_mem {γ : H → W} {a b z : H} (h : γ z = γ a ∨ γ z = γ b) :
    mergeCol γ a b z = γ a := by
  unfold mergeCol
  split_ifs with h'
  · rfl
  · exact h.resolve_right h'

theorem mergeCol_congr {γ : H → W} {a b z z' : H} (h : γ z = γ z') :
    mergeCol γ a b z = mergeCol γ a b z' := by
  unfold mergeCol
  rw [h]

/-- The common part of the two kinds of steps. -/
theorem Inv.remove (hI : Inv α₀ S γ A) {a : H} (ha : a ∈ A) (σ' : Perm H) :
    (∀ d, (⟨σ', S.α * swap a (α₀ a)⟩ : RotState H).α d ≠ d ↔ d ∈ A \ {a, α₀ a}) ∧
      (∀ d ∈ A \ {a, α₀ a}, (⟨σ', S.α * swap a (α₀ a)⟩ : RotState H).α d = α₀ d) := by
  have hαa : S.α a = α₀ a := hI.rev a ha
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · change (S.α * swap a (α₀ a)) d ≠ d ↔ _
    rw [RotState.active_remove hI.wf hαa, hI.act d]
    simp [Finset.mem_sdiff]
  · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    change (S.α * swap a (α₀ a)) d = _
    rw [RotState.α_remove hI.wf hαa, ite_false_of hd.2.1, ite_false_of hd.2.2, hI.rev d hd.1]

/-- **One step** keeps the invariant and the bound. -/
theorem Inv.step (hI : Inv α₀ S γ A) {B : ℤ} (hB : S.Bound B) (s : Bool × H) (ha : s.2 ∈ A)
    (hne : γ s.2 ≠ γ (α₀ s.2)) :
    Inv α₀ (stepRun α₀ S γ A s).1 (stepRun α₀ S γ A s).2.1 (stepRun α₀ S γ A s).2.2 ∧
      (stepRun α₀ S γ A s).1.Bound B := by
  obtain ⟨k, a⟩ := s
  simp only at ha hne
  set b := α₀ a with hbdef
  have hαa : S.α a = b := hI.rev a ha
  have hab : a ≠ b := fun h => (hI.act a).2 ha (by rw [hαa, h])
  have hb : S.α b = a := by rw [← hαa, hI.wf.α_α]
  have hloop := hI.not_sameCycle hne
  have hbact : S.α b ≠ b := by rw [hb]; exact hab
  have haact : S.α a ≠ a := by rw [hαa]; exact Ne.symm hab
  have hrem := hI.remove ha
  cases k with
  | false =>
    refine ⟨⟨hI.wf.delete hαa, fun d => ?_, fun x y hx hy hxy => ?_, (hrem _).1,
      (hrem _).2⟩, hB.delete hI.wf hab hαa hloop⟩
    · change γ ((S.delete a b).σ d) = γ d
      by_cases hda : d = a
      · rw [hda]; exact congrArg γ (isolatePair_apply_left _ _ _)
      by_cases hdb : d = b
      · rw [hdb]; exact congrArg γ (isolatePair_apply_right _ _ _)
      rw [RotState.delete_σ_apply hloop hda hdb]
      split_ifs with h1 h2
      · rw [hI.col, ← h1, hI.col]
      · rw [hI.col, ← h2, hI.col]
      · exact hI.col d
    · change (S.α * swap a b) x ≠ x at hx
      change (S.α * swap a b) y ≠ y at hy
      rw [RotState.active_remove hI.wf hαa] at hx hy
      exact (isolatePair_sameCycle_iff S.σ a b x y hx.2.1 hx.2.2 hy.2.1 hy.2.2).2
        (hI.same x y hx.1 hy.1 hxy)
  | true =>
    have hcol : ∀ d, mergeCol γ a b ((S.contract a b).σ d) = mergeCol γ a b d := by
      intro d
      by_cases hda : d = a
      · rw [hda]; exact congrArg _ (isolatePair_apply_left _ _ _)
      by_cases hdb : d = b
      · rw [hdb]; exact congrArg _ (isolatePair_apply_right _ _ _)
      rw [RotState.contract_σ_apply hda hdb]
      have hsa := hI.col a
      have hsb := hI.col b
      split_ifs with h1 h2 h3 h4
      · rw [mergeCol_of_mem (Or.inl hsa), mergeCol_of_mem (Or.inl (by rw [← hI.col d, h1]))]
      · rw [mergeCol_of_mem (Or.inr hsb), mergeCol_of_mem (Or.inl (by rw [← hI.col d, h1]))]
      · rw [mergeCol_of_mem (Or.inr hsb), mergeCol_of_mem (Or.inr (by rw [← hI.col d, h3]))]
      · rw [mergeCol_of_mem (Or.inl hsa), mergeCol_of_mem (Or.inr (by rw [← hI.col d, h3]))]
      · exact mergeCol_congr (hI.col d)
    refine ⟨⟨hI.wf.contract hαa, hcol, fun x y hx hy hxy => ?_, (hrem _).1, (hrem _).2⟩, ?_⟩
    · change (S.α * swap a b) x ≠ x at hx
      change (S.α * swap a b) y ≠ y at hy
      rw [RotState.active_remove hI.wf hαa] at hx hy
      change (isolatePair (S.σ * swap a b) a b).SameCycle x y
      rw [isolatePair_sameCycle_iff _ a b x y hx.2.1 hx.2.2 hy.2.1 hy.2.2]
      have hsame : ∀ u v, S.α u ≠ u → S.α v ≠ v → γ u = γ v →
          (S.σ * swap a b).SameCycle u v := fun u v hu hv h =>
        sameCycle_mul_swap_of_sameCycle hloop (hI.same u v hu hv h)
      have hab' := sameCycle_mul_swap hloop
      change mergeCol γ a b x = mergeCol γ a b y at hxy
      unfold mergeCol at hxy
      by_cases hxb : γ x = γ b <;> by_cases hyb : γ y = γ b
      · exact hsame x y hx.1 hy.1 (hxb.trans hyb.symm)
      · rw [ite_true_of hxb, ite_false_of hyb] at hxy
        exact (hsame x b hx.1 hbact hxb).trans (hab'.symm.trans
          (hsame a y haact hy.1 hxy))
      · rw [ite_false_of hxb, ite_true_of hyb] at hxy
        exact (hsame x a hx.1 haact hxy).trans (hab'.trans (hsame b y hbact hy.1 hyb.symm))
      · rw [ite_false_of hxb, ite_false_of hyb] at hxy
        exact hsame x y hx.1 hy.1 hxy
    · change (S.contract a b).Bound B
      by_cases hiso : S.σ a = a ∧ S.σ b = b
      · have heq : S.contract a b = S.delete a b := by
          have hσ : isolatePair (S.σ * swap a b) a b = isolatePair S.σ a b := by
            ext d
            by_cases hda : d = a
            · rw [hda, isolatePair_apply_left, isolatePair_apply_left]
            by_cases hdb : d = b
            · rw [hdb, isolatePair_apply_right, isolatePair_apply_right]
            have h1 := RotState.contract_σ_apply (S := S) hda hdb
            have h2 := RotState.delete_σ_apply (S := S) hloop hda hdb
            change isolatePair (S.σ * swap a b) a b d = _ at h1
            change isolatePair S.σ a b d = _ at h2
            rw [h1, h2]
            have hda' : S.σ d ≠ a := fun h => hda (S.σ.injective (h.trans hiso.1.symm))
            have hdb' : S.σ d ≠ b := fun h => hdb (S.σ.injective (h.trans hiso.2.symm))
            simp [hda', hdb']
          unfold RotState.contract RotState.delete
          rw [hσ]
        rw [heq]
        exact hB.delete_isolated hI.wf hab hαa hiso.1 hiso.2
      · exact hB.contract hI.wf hab hαa hloop hiso

/-- **A valid list of steps** keeps the invariant and the bound. -/
theorem Inv.run (L : List (Bool × H)) :
    ∀ (S : RotState H) (γ : H → W) (A : Finset H), Inv α₀ S γ A → ∀ {B : ℤ}, S.Bound B →
      Valid α₀ γ A L → Inv α₀ (run α₀ S γ A L).1 (run α₀ S γ A L).2.1 (run α₀ S γ A L).2.2 ∧
        (run α₀ S γ A L).1.Bound B := by
  induction L with
  | nil => intro S γ A hI B hB _; exact ⟨hI, hB⟩
  | cons s L ih =>
    intro S γ A hI B hB hV
    obtain ⟨ha, hne, hV'⟩ := hV
    obtain ⟨hI', hB'⟩ := hI.step hB s ha hne
    exact ih _ _ _ hI' hB' hV'

end Step

/-! ### Counting cycles through an injection -/

/-- If `ι` carries a permutation `q` into `p`, and `p` fixes the points outside the range of
`ι`, then `p` has the cycles of `q` and one fixed point for every point outside the range. -/
theorem cycleCard_of_semiconj {G : Type} [Finite G] [DecidableEq G] (p : Perm H) (q : Perm G)
    (ι : G → H) (hι : Function.Injective ι) (hcomm : ∀ g, ι (q g) = p (ι g))
    (hfix : ∀ h, (∀ g, ι g ≠ h) → p h = h) :
    cycleCard p = cycleCard q + Nat.card {h : H // ∀ g, ι g ≠ h} := by
  classical
  have hpow : ∀ (n : ℕ) g, ι ((q ^ n) g) = (p ^ n) (ι g) := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih => intro g; rw [pow_succ', Perm.mul_apply, hcomm, ih, pow_succ', Perm.mul_apply]
  let l : H → Cycles q ⊕ {h : H // ∀ g, ι g ≠ h} := fun h =>
    if hh : ∃ g, ι g = h then Sum.inl (label q (Classical.choose hh))
    else Sum.inr ⟨h, fun g hg => hh ⟨g, hg⟩⟩
  have hl : ∀ g, l (ι g) = Sum.inl (label q g) := by
    intro g
    have hh : ∃ g', ι g' = ι g := ⟨g, rfl⟩
    simp only [l, dite_eq_left hh]
    rw [hι (Classical.choose_spec hh)]
  have hl' : ∀ h (hh : ∀ g, ι g ≠ h), l h = Sum.inr ⟨h, hh⟩ := by
    intro h hh
    have : ¬∃ g, ι g = h := fun ⟨g, hg⟩ => hh g hg
    simp only [l, dite_eq_right this]
  have hcard : cycleCard p = Nat.card (Cycles q ⊕ {h : H // ∀ g, ι g ≠ h}) := by
    refine cycleCard_eq_of_label p l ?_ ?_ ?_
    · intro h
      by_cases hh : ∃ g, ι g = h
      · obtain ⟨g, rfl⟩ := hh
        rw [← hcomm, hl, hl, label_apply]
      · have hh' : ∀ g, ι g ≠ h := fun g hg => hh ⟨g, hg⟩
        rw [hfix h hh']
    · rintro (z | ⟨h, hh⟩)
      · obtain ⟨g, rfl⟩ := label_surjective q z
        exact ⟨ι g, hl g⟩
      · exact ⟨h, hl' h hh⟩
    · intro x y hxy
      by_cases hx : ∃ g, ι g = x
      · obtain ⟨g, rfl⟩ := hx
        by_cases hy : ∃ g, ι g = y
        · obtain ⟨g', rfl⟩ := hy
          rw [hl, hl] at hxy
          have hs := (label_eq_iff q g g').1 (Sum.inl_injective hxy)
          obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
          exact ⟨n, by rw [zpow_natCast, ← hpow, hn]⟩
        · rw [hl, hl' y fun g hg => hy ⟨g, hg⟩] at hxy
          exact absurd hxy Sum.inl_ne_inr
      · have hx' : ∀ g, ι g ≠ x := fun g hg => hx ⟨g, hg⟩
        by_cases hy : ∃ g, ι g = y
        · obtain ⟨g', rfl⟩ := hy
          rw [hl' x hx', hl] at hxy
          exact absurd hxy Sum.inr_ne_inl
        · rw [hl' x hx', hl' y fun g hg => hy ⟨g, hg⟩] at hxy
          have : x = y := congrArg Subtype.val (Sum.inr_injective hxy)
          rw [this]
  rw [hcard, Nat.card_sum]
  rfl

/-! ### The rotation of the minor -/

section Final

variable {D V E : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E]

/-- **Rotation minors.** A valid reduction of a host rotation state with `Bound S₀ B` to a copy
of a finite loopless multigraph `G` of minimum degree at least two gives a rotation of `G` with
`2c - B ≤ |V| - |E| + #faces`, for every surjective colouring of the vertices by `c` colours that
is constant along edges. -/
theorem minor_rotation (S₀ : RotState H) (hS₀ : S₀.WF) (hact₀ : ∀ d, S₀.α d ≠ d) {B : ℤ}
    (hB : S₀.Bound B) (t : H → W) (ht1 : ∀ d, t (S₀.σ d) = t d)
    (ht2 : ∀ x y, t x = t y → S₀.σ.SameCycle x y) (L : List (Bool × H))
    (hL : Valid S₀.α t Finset.univ L)
    (rev : D → D) (vertex : D → V) (edge : D → E) (hrr : ∀ d, rev (rev d) = d)
    (hfib : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d)
    (hsurj : Function.Surjective edge) (hdeg : ∀ v, 2 ≤ Fintype.card {d // vertex d = v})
    (ι : D → H) (hι : Function.Injective ι)
    (hrange : ∀ h, h ∈ (run S₀.α S₀ t Finset.univ L).2.2 ↔ ∃ g, ι g = h)
    (hιrev : ∀ g, S₀.α (ι g) = ι (rev g)) (ρ : V → W) (hρ : Function.Injective ρ)
    (hγ : ∀ g, (run S₀.α S₀ t Finset.univ L).2.1 (ι g) = ρ (vertex g))
    (c : ℕ) (κ : V → Fin c) (hκs : Function.Surjective κ)
    (hκe : ∀ d, κ (vertex (rev d)) = κ (vertex d)) :
    ∃ next : Perm D, IsRotation next vertex ∧
      2 * (c : ℤ) - B ≤ (Fintype.card V : ℤ) - Fintype.card E +
        faceCount (Function.Involutive.toPerm rev hrr) next := by
  classical
  have hI0 : Inv S₀.α S₀ t Finset.univ :=
    ⟨hS₀, ht1, fun x y _ _ h => ht2 x y h, fun d => by simp [hact₀ d], fun _ _ => rfl⟩
  obtain ⟨hI, hBf⟩ := Inv.run L S₀ t Finset.univ hI0 hB hL
  set R := run S₀.α S₀ t Finset.univ L with hR
  set S := R.1
  set γ := R.2.1
  set A := R.2.2
  -- the rotation of `G`
  have hιA : ∀ g, ι g ∈ A := fun g => (hrange _).2 ⟨g, rfl⟩
  have hex : ∀ g, ∃ g', ι g' = S.σ (ι g) := fun g =>
    (hrange _).1 ((hI.act _).1 (hI.wf.active_σ ((hI.act _).2 (hιA g))))
  let nf : D → D := fun g => Classical.choose (hex g)
  have hnf : ∀ g, ι (nf g) = S.σ (ι g) := fun g => Classical.choose_spec (hex g)
  have hnf_inj : Function.Injective nf := fun g g' h =>
    hι (S.σ.injective (by rw [← hnf, ← hnf, h]))
  let next : Perm D := Equiv.ofBijective nf (Finite.injective_iff_bijective.1 hnf_inj)
  have hnext : ∀ g, ι (next g) = S.σ (ι g) := hnf
  have hαι : ∀ g, S.α (ι g) = ι (rev g) := fun g => by rw [hI.rev _ (hιA g), hιrev]
  have hvert : ∀ g, vertex (next g) = vertex g := fun g => by
    apply hρ
    rw [← hγ, ← hγ, hnext, hI.col]
  have hpowι : ∀ (n : ℕ) g, ι ((next ^ n) g) = (S.σ ^ n) (ι g) := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ n ih => intro g; rw [pow_succ', Perm.mul_apply, hnext, ih, pow_succ', Perm.mul_apply]
  have hrot : IsRotation next vertex := by
    refine ⟨hvert, fun x y hxy => ?_⟩
    have hs := hI.same (ι x) (ι y) ((hI.act _).2 (hιA x)) ((hI.act _).2 (hιA y))
      (by rw [hγ, hγ, hxy])
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast]; exact hι (by rw [hpowι, hn])⟩
  refine ⟨next, hrot, ?_⟩
  -- counting cycles
  let revP := Function.Involutive.toPerm rev hrr
  have hout : ∀ h, (∀ g, ι g ≠ h) → S.α h = h := fun h hh => by
    by_contra hne
    obtain ⟨g, hg⟩ := (hrange h).1 ((hI.act h).1 hne)
    exact hh g hg
  have hfixσ : ∀ h, (∀ g, ι g ≠ h) → S.σ h = h := fun h hh => hI.wf.σ_dead h (hout h hh)
  have c1 := cycleCard_of_semiconj S.σ next ι hι hnext hfixσ
  have c2 := cycleCard_of_semiconj S.α revP ι hι (fun g => (hαι g).symm) hout
  have c3 := cycleCard_of_semiconj (S.σ * S.α) (facePerm revP next) ι hι
    (fun g => by
      rw [facePerm_apply, Perm.mul_apply, hnext]
      exact congrArg S.σ (hαι g).symm)
    (fun h hh => by rw [Perm.mul_apply, hout h hh, hfixσ h hh])
  have hdead : (S.dead.card : ℤ) = Nat.card {h : H // ∀ g, ι g ≠ h} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    ext h
    simp only [RotState.mem_dead, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh g hg
      exact (hI.act h).2 ((hrange h).2 ⟨g, hg⟩) hh
    · exact hout h
  have hV : cycleCard next = Fintype.card V := by
    rw [cycleCard_eq_of_label next vertex hvert ?_ (fun x y h => hrot.sameCycle x y h),
      Nat.card_eq_fintype_card]
    intro v
    have h2 := hdeg v
    obtain ⟨⟨d, hd⟩⟩ : Nonempty {d // vertex d = v} := Fintype.card_pos_iff.1 (by omega)
    exact ⟨d, hd⟩
  have hE : cycleCard revP = Fintype.card E := by
    rw [cycleCard_eq_of_label revP edge (fun d => (hfib d (rev d)).2 (Or.inr rfl)) hsurj ?_,
      Nat.card_eq_fintype_card]
    intro x y h
    rcases (hfib y x).1 h with h' | h'
    · rw [h']
    · rw [h']
      exact ⟨1, by rw [zpow_one]; exact hrr y⟩
  -- the colouring of the final state by the colours of the vertices of `G`
  let κf : H → Option (Fin c) := fun h =>
    if hh : ∃ g, ι g = h then some (κ (vertex (Classical.choose hh))) else none
  have hκf : ∀ g, κf (ι g) = some (κ (vertex g)) := by
    intro g
    have hh : ∃ g', ι g' = ι g := ⟨g, rfl⟩
    simp only [κf, dite_eq_left hh]
    rw [hι (Classical.choose_spec hh)]
  have hcol : S.IsColouring κf := by
    intro h
    by_cases hh : ∃ g, ι g = h
    · obtain ⟨g, rfl⟩ := hh
      refine ⟨by rw [← hnext, hκf, hκf, hvert], by rw [hαι, hκf, hκf, hκe]⟩
    · have hh' : ∀ g, ι g ≠ h := fun g hg => hh ⟨g, hg⟩
      exact ⟨by rw [hfixσ h hh'], by rw [hout h hh']⟩
  have hncol : S.ncol κf = c := by
    unfold RotState.ncol
    have himg : S.active.image κf = Finset.univ.image some := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, RotState.mem_active]
      constructor
      · rintro ⟨h, hh, rfl⟩
        obtain ⟨g, rfl⟩ := (hrange h).1 ((hI.act h).1 hh)
        exact ⟨_, (hκf g).symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨v, rfl⟩ := hκs i
        have h2 := hdeg v
        obtain ⟨⟨d, hd⟩⟩ : Nonempty {d // vertex d = v} := Fintype.card_pos_iff.1 (by omega)
        exact ⟨ι d, (hI.act _).2 (hιA d), by rw [hκf, hd]⟩
    rw [himg, Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
      Fintype.card_fin]
  have hb := hBf (Option (Fin c)) κf hcol
  rw [hncol] at hb
  unfold RotState.chi at hb
  unfold faceCount
  rw [c1, c2, c3, hdead, hV, hE] at hb
  push_cast at hb ⊢
  linarith

/-- **Minors of the 1-skeleton of a surface.** If a finite loopless multigraph `G` of minimum
degree at least two is obtained from the 1-skeleton of a connected coherently oriented
triangulated surface `K` with `χ(K) = 2 - 2g` by a valid list of deletions and contractions, then
`G` has a rotation system of genus at most `g` with `c` components, for every surjective colouring
of its vertices by `c` colours that is constant along edges. -/
theorem hasRotationOfGenusLEWith_of_surface_minor {X : Type} [Fintype X] [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} (hK : TopComb.TriangulatedSurfaces.IsTriangulatedSurface K)
    (hc : TopComb.Pseudomanifold.IsConnectedComplex K) {o : X → X → X → Prop}
    (ho : TopComb.TriangulatedSurfaces.IsCoherentOrientation K o) (g : ℕ)
    (hχ : K.eulerChar = 2 - 2 * (g : ℤ)) (L : List (Bool × SDart K))
    (hL : Valid (surfaceState hK ho).α (fun d : SDart K => d.1.1) Finset.univ L)
    (rev : D → D) (vertex : D → V) (edge : D → E) (hrr : ∀ d, rev (rev d) = d)
    (hloop : ∀ d, vertex (rev d) ≠ vertex d) (hfib : ∀ d a, edge a = edge d ↔ a = d ∨ a = rev d)
    (hsurj : Function.Surjective edge) (hdeg : ∀ v, 2 ≤ Fintype.card {d // vertex d = v})
    (ι : D → SDart K) (hι : Function.Injective ι)
    (hrange : ∀ h, h ∈ (run (surfaceState hK ho).α (surfaceState hK ho) (fun d => d.1.1)
      Finset.univ L).2.2 ↔ ∃ g, ι g = h)
    (hιrev : ∀ g, (surfaceState hK ho).α (ι g) = ι (rev g)) (ρ : V → X)
    (hρ : Function.Injective ρ)
    (hγ : ∀ g, (run (surfaceState hK ho).α (surfaceState hK ho) (fun d => d.1.1) Finset.univ
      L).2.1 (ι g) = ρ (vertex g))
    (c : ℕ) (κ : V → Fin c) (hκs : Function.Surjective κ)
    (hκe : ∀ d, κ (vertex (rev d)) = κ (vertex d)) :
    HananiTutteGenusThree.Corollary.HasRotationOfGenusLEWith c D V E rev vertex edge g := by
  obtain ⟨next, hrot, hineq⟩ := minor_rotation (surfaceState hK ho) (surfaceState_wf hK ho)
    (fun d => (RotState.mem_active _).1 (surfaceState_active hK ho d))
    (bound_surfaceState hK ho hc) (fun d => d.1.1) (fun _ => rfl)
    (fun x y h => surface_vertex_sameCycle hK ho x y h) L hL rev vertex edge hrr hfib hsurj hdeg
    ι hι hrange hιrev ρ hρ hγ c κ hκs hκe
  refine hasRotationOfGenusLEWith_of_rotation hrr hloop hfib hsurj hdeg next hrot c g ?_
  rw [hχ] at hineq
  linarith

end Final

end HananiTutteGenusThree.Embedding
