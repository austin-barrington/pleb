# Formatting

`pleb fmt` is a total, deterministic function from source text to source text. It is idempotent: `fmt(fmt(x)) == fmt(x)`. There are no flags, no configuration, no exceptions.

The rules below are the specification. If the formatter and a human disagree, the formatter is right.

## Whitespace

- **Indentation** is 4 spaces. No tabs, ever. A tab in the input is an error E306 ("tab where space expected") unless it is inside a string literal.
- **One statement per line.** Two statements on one line are an error. (This is the opposite of Go/C, where `;` is the separator; in Pleb the newline is the terminator and the line is the unit.)
- **No trailing whitespace** at end of line.
- **No blank lines** inside a block of consecutive statements, except to separate *logical groups* — and a logical group is a run of statements where each depends on the one before. The formatter does not infer intent; it collapses consecutive blank lines to one and strips leading/trailing blank lines inside blocks.
- **Files end with exactly one newline.**

## Spaces

- Around binary operators: one space on each side.
  ```
  a + b
  x == y
  m[k]
  ```
- After commas: one space. Before commas: none.
  ```
  f(a, b, c)
  [1, 2, 3]
  ```
- After `:`, `:=`, `=>`, `->`: one space. Before: none (except `:=` where the left is a name).
- After keywords `func`, `if`, `else`, `for`, `return`, `import`, `type`, `law`, `proof`, `auto`, `struct`, `choice`, `const`: one space, unless immediately followed by `{` or `(`.
- Before `(`, `[`, `{`: no space.
  ```
  f(x)
  xs[0]
  User{name: "a"}
  ```
- Between a function name and its `(`: no space.
  ```
  print("hi")        # correct
  print ("hi")       # E306
  ```

## Braces

- Opening `{` on the same line as the construct. Closing `}` on its own line, indented to the level of the construct.
  ```
  func main() err {
      print("hi")
      return noerr
  }
  ```
- `else`, `else if` on the line immediately after the preceding `}`, no blank line.
  ```
  if x {
      a()
  } else if y {
      b()
  } else {
      c()
  }
  ```
- A one-line block is allowed and is preserved as one line if and only if the input was one line and the body is a single expression-statement. The formatter does not expand or collapse; it preserves the author's choice here and only.
  ```
  if x > 0 { return x }   # preserved
  ```
  (This is the one place the formatter is not normalizing. It is a deliberate exception to keep `if`-expressions readable.)

## Lines

- **Maximum line length: 100 characters.** If a line exceeds it, the formatter breaks at the rightmost "break point" (a binary operator, a comma, or before an `=` in a declaration), indents the continuation by 8 spaces, and repeats.
  ```
  result := some_long_function(first_argument, second_argument,
                               third_argument, fourth_argument)
  ```
- **Function signatures** that exceed 100 chars break after `(`, one parameter per line, closing `)` on its own line:
  ```
  func do_thing(
      a: int,
      b: str,
      c: list<int>,
  ) (int, err) {
  ```
- **Import lists** are sorted by path, one per line, grouped: `std/*` first, then local, then external, with one blank line between groups.

## Alignment

Columnar constructs are aligned by whitespace so that the second column (type, value, or payload) starts at the same position on every line of a block. The column position is `1 + the width of the widest entry in the block`. A single space separates the columns when no padding is needed. No tabs are ever used for alignment.

The rule applies to:

1. **`struct` and `choice` bodies** — field/variant names pad to the longest name, types line up.
   ```
   struct User {
       name:  str,
       age:   int,
       email: str,
   }

   choice Shape {
       circle   (float),
       rect     (float, float),
       triangle (float, float, float),
   }
   ```
2. **Runs of consecutive local bindings** (`name := expr`) — the `:=` signs line up, and the first token of each value lines up with the others. A run is a maximal consecutive sequence of binding statements (any other statement breaks the run).
   ```
   width  := box.width
   height := box.height
   area   := width * height
   ```
3. **Broken function signatures** — parameters break one per line and are aligned as in rule 1.
   ```
   func do_thing(
       alpha: int,
       beta:  str,
       gamma: list<int>,
   ) (int, err) {
   ```
4. **`const` blocks** — a consecutive run of top-level `const` declarations aligns names and values like rule 2.
   ```
   MAX_RETRIES  = 3
   MAX_TIMEOUT  = 30
   RETRY_BASE   = 100
   ```

Alignment is computed per block: adding, removing, or renaming an entry re-aligns only that block. Two runs of the same text with no entry change always produce the same output, so the rule is total, deterministic, and idempotent.

If padding would push any line past the 100-character limit, the block falls back to single-space separation on every line (a block is never partially aligned).

## Order

Top-level items in a file are ordered:

1. `import` statements
2. `const` declarations
3. `type` / `struct` / `choice` declarations
4. `func` declarations (in declaration order; the formatter does not sort functions)
5. `law` / `proof` pairs (each law immediately followed by its proof, no gap)

Within a `struct` or `choice`, fields/variants are in source order (not sorted).

## Naming conventions

The formatter does not rename. But the linter (run with `pleb check --lint`) warns on:

| Warning | Rule |
|---------|------|
| W101 | local variables are `snake_case` |
| W102 | `struct`/`choice`/type names are `CamelCase` |
| W103 | function names are `snake_case` |
| W104 | `const` names are `SCREAMING_SNAKE` |
| W105 | acronyms of length > 2 are not all-caps in identifiers (`HttpServer`, not `HTTPServer`, not `HTTPSERVER`) |

These are warnings, not errors. The formatter does not enforce them; `pleb check --lint` does (default `pleb check` emits no style warnings).

## Why one way

Style is a tax. Every argument about semicolons, braces, and spacing is a tax on every reader of every file, forever. `pleb fmt` removes the tax. The rules above are not beautiful; they are *total*. Given any well-formed Pleb program, the formatter produces exactly one output, and that output is the canonical form.

If a rule above is missing or ambiguous, that is a bug. File it. The formatter's behavior is the specification.
