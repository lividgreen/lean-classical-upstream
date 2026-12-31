module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

/-!
# Classes that shatter no two points

A class of `{0, 1}`-valued functions shatters no two points of a finite set `S` when, for every two
distinct points of `S`, some pair of labels is taken by no member of the class at them: the class
has Vapnik–Chervonenkis dimension at most one on `S`. This module reads such a class, given as a
family `H : ι → X → Bool` with a finite set `P` of members, through the one-inclusion graph of
Haussler, Littlestone and Warmuth (1994, "Predicting `{0,1}`-functions on randomly drawn points",
*Information and Computation* 115): the members are its vertices and two members are adjacent when
they differ at exactly one point of `S`. Two hypotheses recur, written inline: the members are
distinct on `S`, and no two points of `S` are shattered.

## Main results

* `VCDimensionOne.exists_mem_unique_label` — a class of at least two members that are distinct on
  `S` and shatter no two points of `S` has a member alone on its side of some point of `S`: no
  other member has its label there.
* `VCDimensionOne.exists_step_toward` — a class with one more member than points, distinct on `S`
  and shattering no two points of `S`, has its one-inclusion graph connected with a step toward
  every member: from every member there is, toward every other member, a neighbour that has the
  other's label at the point where it differs from the first.
* `VCDimensionOne.exists_mem_unique_label_nonvacuous` and
  `VCDimensionOne.exists_step_toward_nonvacuous` — the hypotheses of the two statements hold
  together, at the thresholds on two points.
-/

@[expose] public section

namespace VCDimensionOne

variable {ι X : Type*}

/-- **A member alone on its side of a point.** Among at least two members that are distinct on a
finite set `S` of points and shatter no two points of `S`, some member `ℓ` has, at some point `x`
of `S`, a label that no other member has there. Among the pairs of a point and a label that
split the class (taken by some member and not by all), one whose members number least has one
member: were it taken by two members `c₁` and `c₂`, they differ at a second point `x'` of `S`, no
two points being shattered forces every member outside the pair's side to share one label at `x'`,
and the side at `x'` of the label of `c₁` or `c₂` is then a smaller splitting pair. -/
theorem exists_mem_unique_label (H : ι → X → Bool) (P : Finset ι) (S : Finset X)
    (hP : 1 < P.card)
    (hinj : ∀ c ∈ P, ∀ c' ∈ P, (∀ x ∈ S, H c x = H c' x) → c = c')
    (hV : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ u v : Bool, ∀ c ∈ P, ¬ (H c a = u ∧ H c b = v)) :
    ∃ ℓ ∈ P, ∃ x ∈ S, ∀ c ∈ P, H c x = H ℓ x → c = ℓ := by
  classical
  let A : X × Bool → Finset ι := fun p => P.filter fun c => H c p.1 = p.2
  let Spl : Finset (X × Bool) :=
    (S ×ˢ Finset.univ).filter fun p => (A p).Nonempty ∧ A p ≠ P
  have hne : Spl.Nonempty := by
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hP
    obtain ⟨x, hx, hxne⟩ : ∃ x ∈ S, H c₁ x ≠ H c₂ x := by
      by_contra hcon
      push Not at hcon
      exact hne (hinj c₁ hc₁ c₂ hc₂ hcon)
    refine ⟨(x, H c₁ x), ?_⟩
    simp only [Spl, A, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨hx, ⟨c₁, by simp [hc₁]⟩, fun h => ?_⟩
    have : c₂ ∈ P.filter fun c => H c x = H c₁ x := by rw [h]; exact hc₂
    exact hxne (Finset.mem_filter.mp this).2.symm
  obtain ⟨⟨x, b⟩, hmem, hmin⟩ := Finset.exists_min_image Spl (fun p => (A p).card) hne
  simp only [Spl, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hmem
  obtain ⟨hx, hnon, hnall⟩ := hmem
  -- the minimal side has at most one member
  have hle : (A (x, b)).card ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp hlt
    simp only [A, Finset.mem_filter] at hc₁ hc₂
    obtain ⟨x', hx', hxx'⟩ : ∃ x' ∈ S, H c₁ x' ≠ H c₂ x' := by
      by_contra hcon
      push Not at hcon
      exact hc12 (hinj c₁ hc₁.1 c₂ hc₂.1 hcon)
    have hxne : x ≠ x' := by
      rintro rfl
      exact hxx' (hc₁.2.trans hc₂.2.symm)
    obtain ⟨u, v, huv⟩ := hV x hx x' hx' hxne
    have bool₁ : ∀ p q w : Bool, p ≠ q → p = w ∨ q = w := by decide
    have bool₂ : ∀ p q w : Bool, p ≠ q → p ≠ w → q = w := by decide
    have bool₃ : ∀ p u b : Bool, u ≠ b → p ≠ b → p = u := by decide
    -- the missing pattern has the other label at `x`
    have hu : u ≠ b := by
      intro hub
      subst hub
      rcases bool₁ _ _ v hxx' with h | h
      · exact huv c₁ hc₁.1 ⟨hc₁.2, h⟩
      · exact huv c₂ hc₂.1 ⟨hc₂.2, h⟩
    have hub : ∀ c ∈ P, H c x ≠ b → H c x' ≠ v := fun c hc hcb hcv =>
      huv c hc ⟨bool₃ _ u b hu hcb, hcv⟩
    have hsub : A (x', v) ⊆ A (x, b) := by
      intro c hc
      simp only [A, Finset.mem_filter] at hc ⊢
      refine ⟨hc.1, ?_⟩
      by_contra hcb
      exact hub c hc.1 hcb hc.2
    -- one of `c₁ c₂` has label `v` at `x'` and the other not
    have hsplit : ∃ c ∈ A (x, b), c ∈ A (x', v) ∧ ∃ c' ∈ A (x, b), c' ∉ A (x', v) := by
      by_cases h1 : H c₁ x' = v
      · refine ⟨c₁, ?_, ?_, c₂, ?_, ?_⟩
        · simp [A, hc₁]
        · simp [A, hc₁, h1]
        · simp [A, hc₂]
        · simp only [A, Finset.mem_filter, not_and]
          intro _ h
          exact hxx' (h1.trans h.symm)
      · have h2 : H c₂ x' = v := bool₂ _ _ v hxx' h1
        refine ⟨c₂, ?_, ?_, c₁, ?_, ?_⟩
        · simp [A, hc₂]
        · simp [A, hc₂, h2]
        · simp [A, hc₁]
        · simp only [A, Finset.mem_filter, not_and]
          intro _
          exact h1
    obtain ⟨d₁, hd₁, hd₁'', d₂, hd₂, hd₂'⟩ := hsplit
    have hlt' : (A (x', v)).card < (A (x, b)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hd₂' (h ▸ hd₂)⟩)
    have hspl : (x', v) ∈ Spl := by
      simp only [Spl, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨hx', ⟨d₁, hd₁''⟩, fun h => hd₂' ?_⟩
      have h' : A (x', v) = P := h
      rw [h']
      exact (Finset.mem_filter.mp hd₂).1
    exact absurd (hmin (x', v) hspl) (not_le.mpr hlt')
  obtain ⟨ℓ, hℓ⟩ := hnon
  have hsing : A (x, b) = {ℓ} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hℓ, fun c hc => Finset.card_le_one.mp hle c hc ℓ hℓ⟩
  have hℓP : ℓ ∈ P := (Finset.mem_filter.mp hℓ).1
  have hℓx : H ℓ x = b := (Finset.mem_filter.mp hℓ).2
  refine ⟨ℓ, hℓP, x, hx, fun c hc hcx => ?_⟩
  have : c ∈ A (x, b) := Finset.mem_filter.mpr ⟨hc, hcx.trans hℓx⟩
  rw [hsing] at this
  exact Finset.mem_singleton.mp this

/-- The no-two-points-shattered hypothesis passes to a subset of the members and of the points. -/
private theorem noShatter_mono {H : ι → X → Bool} {P P' : Finset ι} {S S' : Finset X}
    (hP : P' ⊆ P) (hS : S' ⊆ S)
    (hV : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ u v : Bool, ∀ c ∈ P, ¬ (H c a = u ∧ H c b = v)) :
    ∀ a ∈ S', ∀ b ∈ S', a ≠ b → ∃ u v : Bool, ∀ c ∈ P', ¬ (H c a = u ∧ H c b = v) := by
  intro a ha b hb hab
  obtain ⟨u, v, h⟩ := hV a (hS ha) b (hS hb) hab
  exact ⟨u, v, fun c hc => h c (hP hc)⟩

/-- Removing a member alone on its side of a point, and that point, keeps the members distinct. -/
private theorem distinct_erase [DecidableEq ι] [DecidableEq X] {H : ι → X → Bool} {P : Finset ι}
    {S : Finset X} {ℓ : ι} {x : X}
    (hinj : ∀ c ∈ P, ∀ c' ∈ P, (∀ z ∈ S, H c z = H c' z) → c = c')
    (huniq : ∀ c ∈ P, H c x = H ℓ x → c = ℓ) :
    ∀ c ∈ P.erase ℓ, ∀ c' ∈ P.erase ℓ, (∀ z ∈ S.erase x, H c z = H c' z) → c = c' := by
  have bool₀ : ∀ p q r : Bool, p ≠ r → q ≠ r → p = q := by decide
  intro c hc c' hc' h
  rw [Finset.mem_erase] at hc hc'
  refine hinj c hc.2 c' hc'.2 fun z hz => ?_
  by_cases hzx : z = x
  · subst hzx
    exact bool₀ _ _ _ (fun e => hc.1 (huniq c hc.2 e)) (fun e => hc'.1 (huniq c' hc'.2 e))
  · exact h z (Finset.mem_erase.mpr ⟨hzx, hz⟩)

/-- **Sauer's lemma at dimension one.** Members that are distinct on a finite set `S` of points and
shatter no two of them number at most one more than the points. -/
private theorem card_le_card_add_one (H : ι → X → Bool) :
    ∀ (n : ℕ) (P : Finset ι) (S : Finset X), S.card = n →
      (∀ c ∈ P, ∀ c' ∈ P, (∀ x ∈ S, H c x = H c' x) → c = c') →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ u v : Bool, ∀ c ∈ P, ¬ (H c a = u ∧ H c b = v)) →
      P.card ≤ S.card + 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro P S hS hinj _
    have : S = ∅ := Finset.card_eq_zero.mp hS
    subst this
    have := Finset.card_le_one.mpr fun a ha b hb => hinj a ha b hb (by simp)
    simpa using this
  | succ n ih =>
    intro P S hS hinj hV
    by_cases hP : 1 < P.card
    · obtain ⟨ℓ, hℓ, x, hx, huniq⟩ := exists_mem_unique_label H P S hP hinj hV
      have h1 := ih (P.erase ℓ) (S.erase x) (by rw [Finset.card_erase_of_mem hx, hS]; rfl)
        (distinct_erase hinj (huniq ·)) (noShatter_mono (Finset.erase_subset _ _)
          (Finset.erase_subset _ _) hV)
      rw [Finset.card_erase_of_mem hℓ, Finset.card_erase_of_mem hx, hS] at h1
      omega
    · omega

/-- **A step toward every member.** In a class with one more member than points, distinct on `S`
and shattering no two points of `S`, from every member `c` there is a step toward every other
member `h`: a member `c'` that differs from `c` at exactly one point `x` of `S` and has there the
label of `h`. In the one-inclusion graph of the class this says the graph is connected with a step
toward every member. The proof is by induction on the number of points: a member `ℓ` alone on its
side of a point `x₀` (`exists_mem_unique_label`) is removed together with `x₀`, the rest being a
class of the same kind with one point fewer; by Sauer's lemma at dimension one some other member
`ℓ'` agrees with `ℓ` off `x₀`, and the three cases (`c = ℓ`, `h = ℓ`, neither) are read off the
smaller class. -/
theorem exists_step_toward (H : ι → X → Bool) (P : Finset ι) (S : Finset X)
    (hinj : ∀ c ∈ P, ∀ c' ∈ P, (∀ x ∈ S, H c x = H c' x) → c = c')
    (hV : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ u v : Bool, ∀ c ∈ P, ¬ (H c a = u ∧ H c b = v))
    (hcard : P.card = S.card + 1) {c h : ι} (hc : c ∈ P) (hh : h ∈ P) (hne : c ≠ h) :
    ∃ c' ∈ P, ∃ x ∈ S, H c' x = H h x ∧ H c' x ≠ H c x ∧ ∀ z ∈ S, z ≠ x → H c' z = H c z := by
  classical
  have bool₀ : ∀ p q r : Bool, p ≠ r → q ≠ r → p = q := by decide
  have main : ∀ (n : ℕ) (P : Finset ι) (S : Finset X), S.card = n →
      (∀ c ∈ P, ∀ c' ∈ P, (∀ x ∈ S, H c x = H c' x) → c = c') →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ u v : Bool, ∀ c ∈ P, ¬ (H c a = u ∧ H c b = v)) →
      P.card = S.card + 1 → ∀ {c h : ι}, c ∈ P → h ∈ P → c ≠ h →
      ∃ c' ∈ P, ∃ x ∈ S, H c' x = H h x ∧ H c' x ≠ H c x ∧ ∀ z ∈ S, z ≠ x → H c' z = H c z := by
    intro n
    induction n with
    | zero =>
      intro P S hS _ _ hcard c h hc hh hne
      have : P.card ≤ 1 := by omega
      exact absurd (Finset.card_le_one.mp this c hc h hh) hne
    | succ n ih =>
      intro P S hS hinj hV hcard c h hc hh hne
      have hP : 1 < P.card := by omega
      obtain ⟨ℓ, hℓ, x₀, hx₀, huniq⟩ := exists_mem_unique_label H P S hP hinj hV
      have hcardP' : (P.erase ℓ).card = (S.erase x₀).card + 1 := by
        rw [Finset.card_erase_of_mem hℓ, Finset.card_erase_of_mem hx₀]
        omega
      have hinj' := distinct_erase hinj huniq
      have hV' := noShatter_mono (H := H) (Finset.erase_subset ℓ P) (Finset.erase_subset x₀ S) hV
      have hS' : (S.erase x₀).card = n := by rw [Finset.card_erase_of_mem hx₀]; omega
      -- the members other than `ℓ` have the label opposite to `ℓ`'s at `x₀`
      have hopp : ∀ g ∈ P, g ≠ ℓ → H g x₀ ≠ H ℓ x₀ := fun g hg hgℓ e => hgℓ (huniq g hg e)
      -- some other member agrees with `ℓ` off `x₀`
      have hℓ' : ∃ ℓ' ∈ P.erase ℓ, ∀ z ∈ S.erase x₀, H ℓ' z = H ℓ z := by
        by_contra hcon
        push Not at hcon
        have hinj'' : ∀ a ∈ P, ∀ b ∈ P, (∀ z ∈ S.erase x₀, H a z = H b z) → a = b := by
          intro a ha b hb hab
          by_cases haℓ : a = ℓ
          · by_cases hbℓ : b = ℓ
            · rw [haℓ, hbℓ]
            · exfalso
              obtain ⟨z, hz, hz'⟩ := hcon b (Finset.mem_erase.mpr ⟨hbℓ, hb⟩)
              exact hz' ((hab z hz).symm.trans (congrArg (H · z) haℓ))
          · by_cases hbℓ : b = ℓ
            · exfalso
              obtain ⟨z, hz, hz'⟩ := hcon a (Finset.mem_erase.mpr ⟨haℓ, ha⟩)
              exact hz' ((hab z hz).trans (congrArg (H · z) hbℓ))
            · refine hinj a ha b hb fun z hz => ?_
              by_cases hzx : z = x₀
              · subst hzx
                exact bool₀ _ _ _ (hopp a ha haℓ) (hopp b hb hbℓ)
              · exact hab z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
        have := card_le_card_add_one H _ P (S.erase x₀) rfl hinj''
          (noShatter_mono (Finset.Subset.refl P) (Finset.erase_subset x₀ S) hV)
        omega
      obtain ⟨ℓ', hℓ'P, hℓ'agree⟩ := hℓ'
      have hℓ'ne : ℓ' ≠ ℓ := (Finset.mem_erase.mp hℓ'P).1
      have hℓ'mem : ℓ' ∈ P := (Finset.mem_erase.mp hℓ'P).2
      have hmemS' : ∀ {z : X}, z ∈ S → z ≠ x₀ → z ∈ S.erase x₀ := fun hz hzx =>
        Finset.mem_erase.mpr ⟨hzx, hz⟩
      by_cases hcℓ : c = ℓ
      · -- a step from `ℓ` to `ℓ'` at `x₀`
        subst hcℓ
        have hhℓ : h ≠ c := fun e => hne e.symm
        refine ⟨ℓ', hℓ'mem, x₀, hx₀, bool₀ _ _ _ (hopp ℓ' hℓ'mem hℓ'ne) (hopp h hh hhℓ),
          hopp ℓ' hℓ'mem hℓ'ne, fun z hz hzx => hℓ'agree z (hmemS' hz hzx)⟩
      · have hcP' : c ∈ P.erase ℓ := Finset.mem_erase.mpr ⟨hcℓ, hc⟩
        by_cases hhℓ : h = ℓ
        · subst hhℓ
          by_cases hcℓ' : c = ℓ'
          · -- a step from `ℓ'` to `ℓ` at `x₀`
            subst hcℓ'
            refine ⟨h, hh, x₀, hx₀, rfl, fun e => hopp c hc hcℓ e.symm, fun z hz hzx => ?_⟩
            exact (hℓ'agree z (hmemS' hz hzx)).symm
          · obtain ⟨c', hc'P, x, hx, h1, h2, h3⟩ := ih (P.erase h) (S.erase x₀) hS' hinj' hV'
              hcardP' hcP' hℓ'P hcℓ'
            have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
            refine ⟨c', (Finset.mem_erase.mp hc'P).2, x, hxS, ?_, h2, fun z hz hzx => ?_⟩
            · rw [h1]
              exact hℓ'agree x hx
            · by_cases hz0 : z = x₀
              · subst hz0
                exact bool₀ _ _ _
                  (hopp c' (Finset.mem_erase.mp hc'P).2 (Finset.mem_erase.mp hc'P).1)
                  (hopp c hc hcℓ)
              · exact h3 z (hmemS' hz hz0) hzx
        · have hhP' : h ∈ P.erase ℓ := Finset.mem_erase.mpr ⟨hhℓ, hh⟩
          obtain ⟨c', hc'P, x, hx, h1, h2, h3⟩ := ih (P.erase ℓ) (S.erase x₀) hS' hinj' hV'
            hcardP' hcP' hhP' hne
          have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
          refine ⟨c', (Finset.mem_erase.mp hc'P).2, x, hxS, h1, h2, fun z hz hzx => ?_⟩
          by_cases hz0 : z = x₀
          · subst hz0
            exact bool₀ _ _ _ (hopp c' (Finset.mem_erase.mp hc'P).2 (Finset.mem_erase.mp hc'P).1)
              (hopp c hc hcℓ)
          · exact h3 z (hmemS' hz hz0) hzx
  exact main S.card P S rfl hinj hV hcard hc hh hne

/-- **The hypotheses of the member alone on its side hold together.** The three members
`c : Fin 3`, each true at the points `x : Fin 2` below it, number more than one, are distinct on the
two points and shatter no two of them. -/
theorem exists_mem_unique_label_nonvacuous :
    let H : Fin 3 → Fin 2 → Bool := fun c x => decide (x.val < c.val)
    1 < (Finset.univ : Finset (Fin 3)).card ∧
      (∀ c ∈ (Finset.univ : Finset (Fin 3)), ∀ c' ∈ (Finset.univ : Finset (Fin 3)),
        (∀ x ∈ (Finset.univ : Finset (Fin 2)), H c x = H c' x) → c = c') ∧
      (∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ b ∈ (Finset.univ : Finset (Fin 2)), a ≠ b →
        ∃ u v : Bool, ∀ c ∈ (Finset.univ : Finset (Fin 3)), ¬ (H c a = u ∧ H c b = v)) := by
  intro H
  dsimp only [H]
  exact ⟨by decide, by decide, by decide⟩

/-- **The hypotheses of the step toward every member hold together.** At the same three members
and two points, the members are distinct on the points, shatter no two of them, and number one more
than the points. -/
theorem exists_step_toward_nonvacuous :
    let H : Fin 3 → Fin 2 → Bool := fun c x => decide (x.val < c.val)
    (∀ c ∈ (Finset.univ : Finset (Fin 3)), ∀ c' ∈ (Finset.univ : Finset (Fin 3)),
        (∀ x ∈ (Finset.univ : Finset (Fin 2)), H c x = H c' x) → c = c') ∧
      (∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ b ∈ (Finset.univ : Finset (Fin 2)), a ≠ b →
        ∃ u v : Bool, ∀ c ∈ (Finset.univ : Finset (Fin 3)), ¬ (H c a = u ∧ H c b = v)) ∧
      (Finset.univ : Finset (Fin 3)).card = (Finset.univ : Finset (Fin 2)).card + 1 := by
  intro H
  dsimp only [H]
  exact ⟨by decide, by decide, by decide⟩

end VCDimensionOne
