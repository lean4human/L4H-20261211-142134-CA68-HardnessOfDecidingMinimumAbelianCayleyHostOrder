import Mathlib

def wishpool_target_prop : Prop :=
  let Word := List Bool
  let TapeSymbol : ℕ → Type := fun extra => Option (Sum Bool (Fin extra))
  let bitSymbol : (extra : ℕ) → Bool → TapeSymbol extra :=
    fun _ bit => some (Sum.inl bit)
  let Configuration : ℕ → ℕ → Type := fun states extra =>
    Fin (states + 1) × List (TapeSymbol extra) × List (TapeSymbol extra)
  let polynomialTime : (Word → Word) → Prop := fun compute =>
    ∃ (states extra : ℕ)
      (transition : Fin (states + 1) → TapeSymbol extra →
        Option (Fin (states + 1) × TapeSymbol extra × Bool))
      (scale degree : ℕ),
      let nextConfig : Configuration states extra → Configuration states extra := fun configuration =>
        let state := configuration.1
        let leftTape := configuration.2.1
        let rightTape := configuration.2.2
        match transition state (rightTape.headD none) with
        | none => configuration
        | some (newState, written, moveRight) =>
          if moveRight then
            (newState, written :: leftTape, rightTape.tail)
          else
            (newState, leftTape.tail, leftTape.headD none :: written :: rightTape.tail)
      ∀ input : Word,
        ∃ time : ℕ, time ≤ scale * (input.length + 1) ^ degree ∧
          let initial : Configuration states extra := (0, [], input.map (bitSymbol extra))
          let final := (List.replicate time ()).foldl (fun configuration _ =>
            nextConfig configuration) initial
          let result := (compute input).map (bitSymbol extra)
          transition final.1 (final.2.2.headD none) = none ∧
            (final.2.2 = result ∨
              ∃ rest : List (TapeSymbol extra), final.2.2 = result ++ (none :: rest))
  let pairWords : Word → Word → Word := fun input certificate =>
    List.replicate input.length true ++ [false] ++ input ++ certificate
  let inNP : (Word → Prop) → Prop := fun language =>
    ∃ (verifier : Word → Word) (scale degree : ℕ),
      polynomialTime verifier ∧
      (∀ word : Word, verifier word = [true] ∨ verifier word = [false]) ∧
      ∀ input : Word, language input ↔
        ∃ certificate : Word, certificate.length ≤ scale * (input.length + 1) ^ degree ∧
          verifier (pairWords input certificate) = [true]
  let encode : (n : ℕ) → (Fin n → Fin n → Bool) → ℤ → Word :=
    fun n adjacency bound =>
      let matrix := (List.ofFn fun i : Fin n =>
        List.ofFn fun j : Fin n => adjacency i j).flatten
      let magnitude := bound.natAbs
      let digits := (List.range (Nat.log2 magnitude + 1)).map (Nat.testBit magnitude)
      List.replicate n true ++ [false] ++ matrix ++ (decide (bound < 0) :: digits)
  let boundedHost : (n : ℕ) → (Fin n → Fin n → Bool) → ℤ → Prop :=
    fun n adjacency bound =>
      ∃ (A : Type) (hostGroup : AddCommGroup A),
        letI : AddCommGroup A := hostGroup
        Finite A ∧ (Nat.card A : ℤ) ≤ bound ∧
          ∃ (S : Set A) (embedding : Fin n → A),
            (0 : A) ∉ S ∧ (∀ x : A, x ∈ S → -x ∈ S) ∧
              Function.Injective embedding ∧
              ∀ i j : Fin n, i ≠ j →
                (adjacency i j = true ↔ embedding i - embedding j ∈ S)
  let hostLanguage : Word → Prop := fun word =>
    ∃ (n : ℕ) (adjacency : Fin n → Fin n → Bool) (bound : ℤ),
      (∀ i : Fin n, adjacency i i = false) ∧
        (∀ i j : Fin n, adjacency i j = adjacency j i) ∧
        word = encode n adjacency bound ∧ boundedHost n adjacency bound
  ∀ language : Word → Prop, inNP language →
    ∃ reduction : Word → Word, polynomialTime reduction ∧
      ∀ input : Word, language input ↔ hostLanguage (reduction input)
