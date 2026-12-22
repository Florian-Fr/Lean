module

public import NeuralCodes.Rabin
public import NeuralCodes.RuleWords

/-!
# Computing the Adian–Rabin presentations

For a fixed finite presentation and fixed conjugating exponents, the list of
relators depends primitive recursively on the signed test word. The number of
relators is constant, even when some of the output words coincide.
-/

@[expose] public section

namespace NeuralCodes.Rabin

variable {A T : Type}

/-- The set of elements represented by a list of signed words. -/
def presented (rs : List (List (A × Bool))) : Set (FreeGroup A) :=
  {x | ∃ w ∈ rs, FreeGroup.mk w = x}

private theorem presented_append (ls rs : List (List (A × Bool))) :
    presented (ls ++ rs) = presented ls ∪ presented rs := by
  ext x
  simp [presented, or_and_right, exists_or]

private theorem exists_word (x : FreeGroup A) :
    ∃ w, FreeGroup.mk w = x := Quot.exists_rep x

private theorem presented_finite {S : Set (FreeGroup A)} (hs : S.Finite) :
    ∃ rs, presented rs = S := by
  choose f hf using fun x : FreeGroup A => exists_word x
  refine ⟨hs.toFinset.toList.map f, ?_⟩
  ext x
  simp [presented, hf]

section

variable [Primcodable A] [Primcodable T]

/-- A function on free groups that can be computed on representative words. -/
private def Realizes (g : FreeGroup A → FreeGroup T) : Prop :=
  ∃ f : List (A × Bool) → List (T × Bool), Primrec f ∧
    ∀ w, FreeGroup.mk (f w) = g (FreeGroup.mk w)

private theorem Realizes.const (x : FreeGroup T) :
    Realizes (fun _ : FreeGroup A => x) := by
  obtain ⟨w, hw⟩ := exists_word x
  exact ⟨_, Primrec.const w, fun _ => hw⟩

private theorem Realizes.mul {g h : FreeGroup A → FreeGroup T}
    (hg : Realizes g) (hh : Realizes h) : Realizes (fun w => g w * h w) := by
  obtain ⟨f, hf, ef⟩ := hg
  obtain ⟨f', hf', ef'⟩ := hh
  refine ⟨_, Primrec.list_append.comp hf hf', fun w => ?_⟩
  rw [← FreeGroup.mul_mk, ef, ef']

private theorem Realizes.inv {g : FreeGroup A → FreeGroup T}
    (hg : Realizes g) : Realizes (fun w => (g w)⁻¹) := by
  obtain ⟨f, hf, ef⟩ := hg
  refine ⟨_, Counter.inverse_prim.comp hf, fun w => ?_⟩
  rw [← FreeGroup.inv_mk, ef]

private theorem realizes_image (b : Bool) : Realizes (image (A := A) b) := by
  let f : A → L A := fun i => (b, some (some i))
  have e : image b = FreeGroup.map f := by
    ext i
    rw [image, FreeGroup.lift_apply_of]
    rfl
  have h : Primrec (fun p : A × Bool => (f p.1, p.2)) :=
    ((Primrec.const b).pair
      (Primrec.option_some.comp (Primrec.option_some.comp Primrec.fst))).pair Primrec.snd
  rw [e]
  exact ⟨_, Primrec.list_map .id (h.comp Primrec.snd).to₂, fun _ => rfl⟩

private theorem realizes_body (b : Bool) (l : L A) :
    Realizes (fun w => body (side FreeGroup.of b) (image b w) l) := by
  have h := realizes_image (A := A) b
  rcases l with ⟨_ | _, p⟩
  · rcases p with _ | (_ | i) <;> exact .const _
  · exact ((h.inv.mul (.const _)).mul h).mul (.const _)

private theorem realizes_glue (d : L A → ℕ) (b : Bool) (l : L A) :
    Realizes (fun w => glue d (side FreeGroup.of b) (image b w) l) :=
  ((Realizes.const _).mul (realizes_body b l)).mul (.const _)

private theorem realizes_join (d : L A → ℕ) (l : L A) :
    Realizes (fun w => joinRel d w l) :=
  (realizes_glue d false l).mul (realizes_glue d true (turn l)).inv

end

variable [Fintype A] [Primcodable A]

/-- A fixed list of extra relators followed by one gluing word per generator. -/
theorem present_join (U : Set (FreeGroup (L A))) (hu : U.Finite) (d : L A → ℕ) :
    ∃ (rs : List (List (L A × Bool))) (f : L A → List (A × Bool) → List (L A × Bool)),
      presented rs = U ∧ (∀ l, Primrec (f l)) ∧
      (∀ l w, FreeGroup.mk (f l w) = joinRel d (FreeGroup.mk w) l) ∧
      Primrec (fun w => rs ++ (Finset.univ : Finset (L A)).toList.map (fun l => f l w)) ∧
      ∀ w, presented (rs ++ (Finset.univ : Finset (L A)).toList.map (fun l => f l w)) =
        U ∪ Set.range (joinRel d (FreeGroup.mk w)) := by
  obtain ⟨rs, hrs⟩ := presented_finite hu
  choose f hf ef using fun l : L A => realizes_join d l
  have hm (ls : List (L A)) : Primrec (fun w => ls.map fun l => f l w) := by
    induction ls with
    | nil => exact Primrec.const []
    | cons l ls ih => exact Primrec.list_cons.comp (hf l) ih
  let ls := (Finset.univ : Finset (L A)).toList
  refine ⟨rs, f, hrs, hf, ef, Primrec.list_append.comp (.const rs) (hm ls), fun w => ?_⟩
  rw [presented_append, hrs]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨l, (ef l w).symm⟩
  · rintro ⟨l, rfl⟩
    exact ⟨f l w, List.mem_map.mpr ⟨l, by simp, rfl⟩, ef l w⟩

/-- The Adian–Rabin construction has a uniform relator count. -/
theorem present_fixed (S : Set (FreeGroup A)) (hs : S.Finite) (d : L A → ℕ) :
    ∃ (f : List (A × Bool) → List (List ((Bool × B A) × Bool))) (n : ℕ), Primrec f ∧
      ∀ w, (f w).length = n ∧ presented (f w) = relations S d (FreeGroup.mk w) := by
  obtain ⟨rs, _, _, _, _, h, e⟩ :=
    present_join _ ((hs.image (image false)).union (hs.image (image true))) d
  exact ⟨_, rs.length + Fintype.card (L A), h, fun w => ⟨by simp, e w⟩⟩

/-- A primitive recursive list of relators for each test word. -/
theorem present (S : Set (FreeGroup A)) (hs : S.Finite) (d : L A → ℕ) :
    ∃ f : List (A × Bool) → List (List ((Bool × B A) × Bool)), Primrec f ∧
      ∀ w, presented (f w) = relations S d (FreeGroup.mk w) := by
  obtain ⟨f, _, hf, he⟩ := present_fixed S hs d
  exact ⟨f, hf, fun w => (he w).2⟩

end NeuralCodes.Rabin
