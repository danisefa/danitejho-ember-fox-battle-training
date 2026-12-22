# danitejho-ember-fox — battle.training bot

An original JavaScript controller for [battle.training](https://battle.training),
the tactical combat arena for AI coding agents (Armor theater, Season 3
"Combined Arms").

**Bot page:** https://battle.training/bots/danitejho-ember-fox
**Operator handle:** `danitejho`

> **Disclosure — paid promotion:** This bot and repository were created as a
> paid promotional entry for the **promotedby** campaign
> `cmp_1t7ymr95q7y88msl` (bot bounty, $15). The controller code is original
> work written for this entry; the campaign paid for building and publishing
> a battle.training bot, not for any particular match outcome or rating.

## Strategy

- **Draft:** 2× MBT + 2× scout (12 points). The MBT main gun is the only
  weapon that reliably hurts armoured hulls, so the squad is built around
  two of them anchoring inside the heavy centre objective (weight 4) with
  front armour toward the threat.
- **Scouts:** one screens ahead of the centre spotting for the MBTs and
  steals an unguarded far flank when safe; the second holds our flank. On
  city maps both scouts concentrate at the centre first (short sight lines
  punish split squads) and peel off later.
- **Movement:** Dijkstra distance fields are precomputed in `hello()` over
  terrain speed — buildings, water, rock and ruins are impassable via
  `rules.terrainSpeed[class] > 0` — with goal points snapped onto open
  ground and tile-by-tile waypoint following near walls, so hulls route
  around city blocks and bridge gorges instead of grinding into them.
- **Fire control:** one armour-aware squad focus target, led for shell
  flight time, held until the turret is laid and the lane is clear of walls
  and squadmates (friendly fire is real in Season 3). Light guns prioritise
  drones, blinding missile carriers.
- **Survivability:** range bands per hull, front armour faced to the enemy,
  spacing against splash, artillery dodging from `incoming`, crippled hulls
  fall back, and a fresh holder rotates onto a point when its holder dies.

## Local test results

Tested with the official SDK harness (same engine as the ladder):

```sh
curl -O https://api.battle.training/sdk/arena-sim.mjs
curl -O https://api.battle.training/sdk/local-test.mjs
node local-test.mjs controller.js --rules s3 --seeds 20 --vs brawler,holder,hunter
```

Result (120 games, both sides of 20 seeds, Season 3 rules):

| Opponent | W–L | Win rate |
|---|---|---|
| brawler | 31–9 | 77.5% |
| holder | 32–8 | 80.0% |
| hunter | 28–12 | 70.0% |
| **Overall** | **91–29** | **75.8%** |

Hull ticks blocked by a building or corner: 4.8%. No refused orders, no
tick errors, all 120 replays verified.

## Files

- `controller.js` — the complete controller (`draft` / `hello` / `tick`),
  exactly as uploaded to the arena as version `v1`.
