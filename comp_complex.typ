#set document(
  title: [Computational complexity by Barak, Arora],
  author: "MZM",
  keywords: ("math"),
  date: auto,
)

#set page(numbering:none)

#align(center + horizon)[
 #text(2em, weight: "bold")[Computational complexity by Barak & Arora]
 #v(1em)
 #text(1.2em, style: "italic")[Study Notes]
]

#pagebreak()


#set page(
  numbering: "1",
  margin: (inside: 2.5cm, outside: 2cm, top: 2.5cm, bottom: 2.5cm),
  header: context {
    let page-num = here().page()
    let is-even = calc.even(page-num)

    let level1 = query(selector(heading.where(level: 1)))
      .rev()
      .find(h => h.location().page() <= page-num)

    let level2 = query(selector(heading.where(level: 2)))
      .rev()
      .find(h => h.location().page() <= page-num)

    let heading-text = if level2 != none { level2.body } else if level1 != none { level1.body } else { "" }

    grid(
      columns: (1fr, 1fr),
      align: (left + horizon, right + horizon),
      if is-even { str(page-num) } else { strong(heading-text) },
      if is-even { strong(heading-text) } else { str(page-num) },
    )
  },
  footer: none,
)

#set heading(numbering: "1.1")

#outline()

#pagebreak()

= Introduction

#include "./chapters/ch0.typ"

#pagebreak()

= Part one: Basic complexity classes

#include "./chapters/p1_ch1.typ"
#pagebreak()
#include "./chapters/p1_ch2.typ"
#pagebreak()
#include "./chapters/p1_ch3.typ"
#pagebreak()
#include "./chapters/p1_ch4.typ"
#pagebreak()
#include "./chapters/p1_ch5.typ"
#pagebreak()
#include "./chapters/p1_ch6.typ"

= Extra:
#pagebreak()
#include "./extra/prob_theory101.typ"
